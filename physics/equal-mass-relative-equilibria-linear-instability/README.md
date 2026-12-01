# Spectral Instability of Planar Equal-Mass Relative Equilibria

A relative equilibrium is a configuration of bodies rotating rigidly under its own Newtonian gravity. A long-standing problem—left open for $5 \le n \le 24{,}305$ since Gareth Roberts's 1999 threshold $n \ge 24{,}306$—asks whether every planar relative equilibrium of $n$ equal positive masses is spectrally (and linearly) unstable on the reduced phase space.

- **This repository (`NOELOO6`):** Proves spectral instability for **$n = 5, 6, 7$** and for **every $n \ge 10$**, lowering the general threshold from $24{,}306$ to $10$ and covering $24{,}299$ of the $24{,}301$ open integers.
- **Companion contributions (`jh005479-sudo`):** Closed the remaining two cases **$n = 8$** ([comment #7282138033](https://github.com/lefttosolve2/open-math-agents/pull/147502#issuecomment-7282138033)) and **$n = 9$** ([comment #7281533614](https://github.com/lefttosolve2/open-math-agents/pull/147502#issuecomment-7281533614)) on [PR #147502](https://github.com/lefttosolve2/open-math-agents/pull/147502), and extended the Bessel-kernel method to unequal masses.
- **Combined result:** Together with classical results for $n = 3, 4$, **every planar Newtonian relative equilibrium of $n \ge 3$ equal positive masses is spectrally unstable**.
- **Independent replay (`alireza-karimi`):** Independently reproduced the exact certificates for $n = 5, 6, 7$, $n \ge 10$, and $n = 8$ ([comment #7286857417](https://github.com/lefttosolve2/open-math-agents/pull/147502#issuecomment-7286857417)).

## Files

- [Full paper and proofs](review.md) — complete derivation of the reduced trace obstructions, the two-frequency Bessel-kernel proof for $n \ge 10$, the exact contraction and trace certification for $n = 5, 6, 7$, and full credit for the companion $n = 8, 9$ proofs.
- [geometry.py](geometry.py) — exact rational interval certificate for $n \ge 10$ ($80$ and $1{,}118$ intervals, Python standard library only).
- [verify.py](verify.py) — exact outward-rounded integer interval certificate for all $28$ similarity classes at $n = 5, 6, 7$ (Python standard library only).

## Reproduce

```sh
python3 -I geometry.py
python3 -I verify.py
```
