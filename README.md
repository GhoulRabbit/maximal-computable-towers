# Maximal towers of computable sets and functions have the same Medvedev degree

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-12 · [Version 1, 2026-12-06](https://github.com/GhoulRabbit/maximal-computable-towers/tree/3eb8e95bdb3277945d5aa46d22d48b6f268f4380)

[Paper page and citation](https://ghoulrabbit.github.io/maximal-computable-towers/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification-4.37.1.json)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/maximal-computable-towers/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/maximal-computable-towers/tree/4390c4129b34529151c18728738bddb86ce3938e). The manuscript remains at version 2.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Version 2

A single value query converts a function tower to a strict set tower. For a maximal weak tower, an arbitrarily slowly growing computable nondecreasing positive query budget suffices. No constant bound works, even for nonuniform reductions counting only distinct input rows. For any fixed strict tower, a comeager set of masks replacing rows by the full set defeats every bounded program.

Theorem 2 is a separation for a single input against all bounded procedures. [TowerDecision.lean](lean/TowerDecision.lean) proves the simultaneous result for partial decision trees. [TowerUniform.lean](lean/TowerUniform.lean) gives the four positive reductions. [TowerCost.lean](lean/TowerCost.lean) treats prescribed budgets and the divergence of finite row bounds. For a function oracle, a query returns one natural number.

第 2 版把每位只读一个函数值的正向转换与弱塔的查询下界放在一起。弱塔转换允许任意慢增长的可计算单调无界预算，却存在一座弱塔，使任何程序都无法在每个输出位置只访问固定上限的输入行来求严格塔或函数塔。对任意固定严格塔，按掩码选取原行或全集，这种坏输入对应的掩码构成余稀集。14 个 Lean 模块重新编译，核查了 44 个声明的公理依赖。


## Computability and strictness of maximal towers

Can a maximal tower of computable functions compute a maximal tower of computable sets? Can every maximal weak set tower be made strict?

Yes to all four parts of Logan McDonald's Question 5.1. Strict maximal set towers, maximal weak set towers, maximal function towers, and families of computable sets with the strong finite intersection property and no computable pseudointersection have the same Medvedev degree. The algorithms also transform potential counterexamples uniformly.

[Logan McDonald, Question 5.1(a)–(d), p. 44](https://arxiv.org/pdf/2607.17512#page=44) · [Lempp, Miller, Nies and Soskova, Journal of Symbolic Logic (2023)](https://doi.org/10.1017/jsl.2022.60)

## 可计算函数塔与集合塔的极大性与严格化

极大可计算函数塔能否算出极大集合塔？可计算集合的极大弱塔能否一致转化为严格塔？

四个方向的答案均为肯定。严格极大集合塔、极大弱集合塔与极大函数塔具有相同的 Medvedev 度。一个有限标签构造同时保证每一层的差集无限并保持极大性。

**Subject areas** · Mathematical logic · Computability theory · Medvedev degrees · Maximal towers

**Citation** · Zirun Nie, *Maximal towers of computable sets and functions have the same Medvedev degree*, preprint, version 2, 2026. [Paper page](https://ghoulrabbit.github.io/maximal-computable-towers/) · [Citation file](CITATION.cff).

## Acknowledgment

I chose computability theory as a direction and asked for a single treatment of McDonald's four questions. Astra, an AI assistant from OpenAI, developed the labelled constructions and the proofs in the first version. For this revision Astra found the one-query construction and the bounded-access separation, wrote the Lean proofs, checked them against Mathlib and revised the text.
