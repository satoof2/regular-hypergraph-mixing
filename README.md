# Rapid mixing of the switch chain for simple regular uniform hypergraphs

**Rapid mixing only / 急速混合に絞った詳説版**

[English PDF](mixing.pdf) · [English LaTeX](mixing.tex) · [日本語版 PDF](ja/mixing.pdf) · [日本語版 LaTeX](ja/mixing.tex)

詳説版の定理1は、全次数に共通する最悪初期状態からの混合時間上界です。第I部（1〜4ページ）では6人の班分けを例に、ハイパーグラフと一様・正則・単純の意味、交換の採否、一様分布への近づき方を図解し、問題設定、混合時間の意味、主結果と関連研究を説明します。第II部（5ページ以降）では、スペクトルギャップ下界への帰着、交換の計数、重み付きドリフト、根付きパターン、三席の二重計数を順に詳しく証明します。完全版の第6節と付録は使いません。

## Lean 4
[Theorem 1 / 定理1の混合時間上界](lean/RHM/Audit.lean) · `RHM.Audit.mixing_and_order`

```sh
cd lean
lake exe cache get
lake build RHM.Audit
```

## Full version / 完全版

[English PDF](main.pdf) · [日本語版 PDF](ja/main.pdf) · [日本語版 LaTeX](ja/main.tex)

大学1年生向けの図解「6人の班分けでわかるハイパーグラフと交換連鎖」　[配布用 PDF](ja/guide.pdf) · [操作できる HTML](ja/guide.html)（保存してブラウザで開く）

[関連研究と応用の再調査（日本語）](ja/related-work.md)

[Main proof](main.tex) · [Interior densities](constant.tex) · [Almost regular degrees](degrees.tex)

日本語版は本文・付録を含む全訳です。本文では、全次数にわたる急速混合とスペクトルギャップの上下界を扱います。付録Aの中間密度での先頭定数と付録Bのほぼ正則系への拡張は、本文とは別の証明案です。

How quickly can two random edges exchange vertices and erase the memory of an initial hypergraph? The chain studied here preserves each labeled vertex degree and forbids duplicate edges at every step. It stays put with probability one half. Otherwise it proposes an unordered pair of distinct edges and one uniform vertex from each. A rejected proposal counts as a step.

For fixed uniformity $r\ge 2$, let $D=\binom{n-1}{r-1}$ be the largest possible degree. On every nontrivial feasible regular state space, Theorem 1 gives

$$
\operatorname{gap}(P)=\Theta_r\left(\frac{\min(d,D-d)}{nd^2}\right).
$$

This yields polynomial worst-start mixing throughout the degree range. At fixed interior densities the relaxation time is of order $n^r$. Determining the sharp total variation mixing time and establishing or ruling out cutoff remain open in this paper.

## Reading guide

| Location | Argument |
| --- | --- |
| Sections 1–2 | Model, connectivity, diameter and the time change under complementation |
| Sections 3–4 | Second moments, weighted drift and rooted pattern estimates |
| Sections 5–6 | Spectral gap bounds and pair codegrees as approximate eigenfunctions |
| Appendix A | Proposed sharp leading constant at interior densities |
| Appendix B | Proposed extension to prescribed degrees of width one |

This is a working paper. The main all-degree argument has received a separate internal check. The two supplementary arguments have not received the same check and are independent of the proof of Theorem 1.

## Reproduction

Build the PDF with [Tectonic](https://tectonic-typesetting.github.io/). The Japanese edition uses xeCJK and Harano Aji fonts from the TeX bundle. Run the finite checks with Python 3.9 or newer, using only the standard library.

~~~sh
tectonic main.tex
(cd ja && tectonic main.tex)
python3 verify.py
~~~

The script enumerates five small state spaces, checks connectivity, proposal symmetry, the holding probability bound and the complement correspondence, and tests the codegree drift identity on the regular cases. These finite checks do not certify the asymptotic estimates.
