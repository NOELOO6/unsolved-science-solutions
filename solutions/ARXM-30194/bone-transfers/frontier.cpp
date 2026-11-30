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
// Close uniquely forced placements inside a short forward window. Every
// legal completion contains each forced placement. Two partial covers
// then reaching the same mask can have their integer weights combined.
using Candidates = std::vector<std::vector<Word>>;
static bool propagate(Word &mask, const Candidates &window) {
    bool changed;
    do {
        changed=false;
        for (size_t h=0; h<window.size(); ++h) {
            if ((mask>>h)&1) continue;
            Word forced=0;
            bool multiple=false;
            for (Word tile:window[h]) {
                if (tile&mask) continue;
                if (forced) { multiple=true; break; }
                forced=tile;
            }
            if (multiple) continue;
            if (!forced) return false;
            mask|=forced;
            changed=true;
        }
    } while (changed);
    return true;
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
    std::vector<Candidates> windows(n+1);
    for (int i=0;i<n;++i) {
        const int width=std::min(24,n-i);
        windows[i].resize(width);
        for (int h=0;h<width;++h) {
            for (Word raw:starts[i+h]) {
                if ((raw<<h)>>h!=raw) throw std::runtime_error("window span overflow");
                Word mask=raw<<h;
                for (int j=h;j<width;++j)
                    if ((mask>>j)&1) windows[i][j].push_back(mask);
            }
        }
    }
    Layer current, next;
    current[0]=1;
    size_t peak=1;
    for (int i=0;i<n;++i) {
        next.clear();
        auto emit = [&](Word state, Word weight) {
            if (propagate(state,windows[i+1])) add(next,state,weight);
        };
        for (const auto &[mask, count]:current) {
            if (mask & 1) {
                emit(mask>>1,count);
            } else {
                for (Word tile:starts[i]) {
                    if (!(mask & tile)) emit((mask|tile)>>1,count);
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
