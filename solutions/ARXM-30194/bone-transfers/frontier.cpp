// Read indexed placement triples from benzel.py and evaluate its exact transfer.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = __uint128_t;
struct Hash {
    size_t operator()(Word x) const {
        auto lo = static_cast<uint64_t>(x);
        auto hi = static_cast<uint64_t>(x >> 64);
        return lo ^ (hi * 0x9e3779b97f4a7c15ULL);
    }
};
using Layer = std::unordered_map<Word,Word,Hash>;

static void add(Layer &layer, Word mask, Word value) {
    auto &count = layer[mask];
    if (~Word(0)-count < value) throw std::overflow_error("count larger than 128 bits");
    count += value;
}
static std::string decimal(Word x) {
    std::string s;
    do {
        s.push_back('0' + static_cast<int>(x % 10));
        x /= 10;
    } while (x);
    std::reverse(s.begin(),s.end());
    return s;
}
int main() {
    int n,m;
    if (!(std::cin >> n >> m) || n < 1 || m < 0) return 1;
    std::vector<std::vector<Word>> starts(n);
    for (int j=0;j<m;++j) {
        int x,y,z;
        if (!(std::cin >> x >> y >> z) || !(0<=x && x<y && y<z && z<n && z-x<128))
            throw std::runtime_error("invalid triple or unsupported span");
        starts[x].push_back(1 | (Word(1)<<(y-x)) | (Word(1)<<(z-x)));
    }
    Layer current, next;
    current[0]=1;
    size_t peak=1;
    for (int i=0;i<n;++i) {
        next.clear();
        for (const auto &[mask, count]:current) {
            if (mask & 1) {
                add(next,mask>>1,count);
            } else {
                for (Word tile:starts[i]) {
                    if (!(mask & tile)) add(next,(mask|tile)>>1,count);
                }
            }
        }
        current.swap(next);
        peak=std::max(peak,current.size());
        if (peak>12000000) throw std::runtime_error("hosted memory limit");
        if (i%30==0) std::cerr<<"cell "<<i<<"/"<<n<<", states "<<current.size()<<"\n";
    }
    std::cout<<decimal(current[0])<<"\n";
    std::cerr<<"peak "<<peak<<" states\n";
}
