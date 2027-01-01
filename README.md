# 把椭圆方程中的平方换成四次方，波还能沿整条曲线为零吗？

**只要波在这条曲线的无穷多个点上取零值，它在整个平面上就只能是零。** 这里的波指固定正频率的光滑亥姆霍兹场。把四次方换成六次方、八次方或更高偶次方，结论仍然成立。

**Hexagon 英文预印本**　[Helmholtz Nodal Sets on Superellipses](https://hexagonmath.org/2612.11682v1)

[Zhongshu Li](https://hexagonmath.org/users/user_abbd0e08-0f77-45cf-b74a-f015d55821b1) · 2612.11682v1 · [阅读 PDF（6 页）](https://hexagonmath.org/pdf/2612.11682v1) · [下载 LaTeX 源码](https://hexagonmath.org/src/2612.11682v1) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.11682v1) · [引用信息](CITATION.cff)

[仓库版 PDF](manuscript/main.pdf) · [论文源码](manuscript/main.tex) · [1996 年的原问题](https://bpb-us-e1.wpmucdn.com/sites.tufts.edu/dist/e/6333/files/2021/01/proc.pdf#page=20) · [Goldbach 最早收录的形式化证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L1219-L1230)

## 从椭圆到四次曲线

一个定义在整个平面上的非零亥姆霍兹场，可以沿着一条椭圆处处为零。把椭圆方程里的平方换成四次方，还能做到吗？

1996 年，阿格拉诺夫斯基与昆托在有关球面平均算子的论文中提出了这族曲线的问题，特别点出了四次情形。原问题见第 11 节命题 11.1 之后。

为什么研究这样的曲线？以波场的零点为圆心，无论半径多大，波场的圆周平均值都是零。若曲线上每个点都是零点，仅凭以这些点为圆心的圆周平均值，就无法把这个波场与恒为零的波场区分开。

## 论文的结论

设 $a,b,k>0$，$n$ 为不小于 4 的偶数。在实平面上取光滑实值函数 $u$，满足

$$
\Delta u + ku = 0, \qquad \Gamma=\{(x,y):ax^n+by^n=1\}.
$$

**若 $u$ 不恒为零，则它在 $\Gamma$ 上只能有有限多个零点。** 频率为 $\sqrt{k}$，不限制波场在无穷远处的增长速度。换成狄利克雷特征函数的语言，这些曲线围成的区域没有一个非零狄利克雷特征函数能延拓为全平面上同一方程的解。

曲线紧致、连通且实解析，因此无穷多个零点已经足以让整条曲线上的限制函数为零。真正需要解释的是，为什么这样的边界值会迫使全平面上的解消失。

## 关键一步：曲线不变，方程变号

先看 $x^4+y^4=1$。把 $u$ 延拓到两个独立的复变量，记为 $F$。同时将两个坐标乘以 $i$，四次方保持不变。仅有这个代数对称性还不够，必须证明**零边界值也能跟着过去**。论文用两个坐标图和一元恒等定理，证明了这一步。

令 $V(x,y)=F(ix,iy)$。两次求导会带出 $i^2=-1$，于是

$$
\Delta V=kV,\qquad V|_{\Gamma}=0.
$$

这时即使 $V$ 取复值，$|V|^2$ 也不可能在内部取得正的最大值。于是 $V$ 在曲线内部恒为零，再由解析延拓得到 $u=0$。对更高偶次幂，只需选取一个 $n$ 次单位根 $\omega$，使 $\operatorname{Re}(\omega^2)<0$。椭圆只有两个候选乘子 $1,-1$，平方都为正，恰好避开了这个论证。

## 与已有工作的关系

- [阿格拉诺夫斯基与昆托，第 11 节](https://bpb-us-e1.wpmucdn.com/sites.tufts.edu/dist/e/6333/files/2021/01/proc.pdf#page=20)还讨论了傅里叶变换为测度的情形。本证明不需要该条件，结论限于上述偶次曲线族，没有解决一般零集分类问题。
- [Khavinson 等人的论文](https://arxiv.org/pdf/2612.30792v1#page=19)给出了全局复延拓。其[定理 1.12](https://arxiv.org/pdf/2612.30792v1#page=5)讨论解析区域的小扰动。这里要处理的是每一条指定的曲线。其复曲线处处光滑，也无法直接套用该文引理 6.3 的交叉分支判据。
- [Rigat 与 Wielonsky 的命题 2.2](https://arxiv.org/pdf/2304.02318v1#page=5)给出了从实点延拓到不可约复代数簇的一般结论。本文用两个坐标图直接完成所需的延拓，再利用曲线的对称性改变谱参数。
- **有限采样**。给定同频、两两不平行的 $m$ 个波向量，从曲线上任意无穷点集中都能挑出 $2m$ 个不同的点，恰好确定全部正弦和余弦系数。这里没有数值稳定性的保证。[有限指数和在圆上的独立性](https://arxiv.org/pdf/1604.06454v2#page=5)说明椭圆也有这种有限采样性质。与椭圆的差异出现在全体亥姆霍兹解上。

## 论文与形式化证明对照

下表中的主证明链接固定在 Goldbach 官方仓库第一次收录该文件的提交。补充证明固定在本仓库的对应版本。实平面在主证明中编码为以实数为标量的复数空间，复延拓的定义域则是两个独立复坐标的乘积。

| 论文位置 | 可逐行核查的证明 |
| --- | --- |
| 定理 1.1 与原问题 | [主定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L1219-L1230) · [刚性结论](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L1211-L1215) · [有限交点](https://github.com/CARL-JOSEPH-LEE/helmholtz-superellipses/blob/078a406a1e8e811e42aadf3f80ef55d00e139c14/Paper/Consequences.lean#L32-L37) · [曲线含无穷多点](https://github.com/CARL-JOSEPH-LEE/helmholtz-superellipses/blob/078a406a1e8e811e42aadf3f80ef55d00e139c14/Paper/Consequences.lean#L12-L29) · [零边界值](https://github.com/CARL-JOSEPH-LEE/helmholtz-superellipses/blob/078a406a1e8e811e42aadf3f80ef55d00e139c14/Paper/Consequences.lean#L40-L45) · [四次情形](https://github.com/CARL-JOSEPH-LEE/helmholtz-superellipses/blob/078a406a1e8e811e42aadf3f80ef55d00e139c14/Paper/Consequences.lean#L48-L52) |
| 引理 2.1 | [高阶导数界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L79-L158) · [泰勒展开](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L347-L373) · [复化](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L261-L287) · [整延拓](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L383-L395) · [旋转平面上的方程](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L733-L755) · [整个复二维空间上的方程](https://github.com/CARL-JOSEPH-LEE/helmholtz-superellipses/blob/078a406a1e8e811e42aadf3f80ef55d00e139c14/Paper/Extension.lean#L40-L67) |
| 引理 2.2 | [坐标图切换](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L485-L535) · [无限零点集](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L574-L598) · [两个独立的单位根](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L627-L664) |
| 定理 1.1 的证明 | [单位根的选择](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L821-L837) · [模平方的拉普拉斯算子为正的条件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L797-L813) · [极大值与紧致性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L868-L907) · [唯一性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L936-L949) · [合并结论](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L959-L999) |
| 引理 4.1 | [极大值处的二阶导数不等式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L1053-L1099) · [配平方](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L1123-L1132) · [内部估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L1134-L1162) · [梯度估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9aa24090f25a942595c348ce2e89bc0fcfacd24a/lean/Conjectures/PaperProblems/HelmholtzSuperellipse.lean#L1165-L1203) |
| 推论 5.1 | [平面波](https://github.com/CARL-JOSEPH-LEE/helmholtz-superellipses/blob/078a406a1e8e811e42aadf3f80ef55d00e139c14/Paper/Sampling.lean#L67-L74) · [恢复系数](https://github.com/CARL-JOSEPH-LEE/helmholtz-superellipses/blob/078a406a1e8e811e42aadf3f80ef55d00e139c14/Paper/Sampling.lean#L79-L117) · [选取一组基](https://github.com/CARL-JOSEPH-LEE/helmholtz-superellipses/blob/078a406a1e8e811e42aadf3f80ef55d00e139c14/Paper/Sampling.lean#L121-L153) · [插值](https://github.com/CARL-JOSEPH-LEE/helmholtz-superellipses/blob/078a406a1e8e811e42aadf3f80ef55d00e139c14/Paper/Sampling.lean#L181-L195) · [代入主定理](https://github.com/CARL-JOSEPH-LEE/helmholtz-superellipses/blob/078a406a1e8e811e42aadf3f80ef55d00e139c14/Paper/Sampling.lean#L206-L219) |

## 本地复现

安装 [Lean 工具链管理器](https://github.com/leanprover/elan) 和 Git 后，在终端运行以下命令。首次运行需要联网下载依赖和编译缓存，无需平台账号或私有文件。

```sh
git clone https://github.com/CARL-JOSEPH-LEE/helmholtz-superellipses.git
cd helmholtz-superellipses
lake exe cache get
lake build
lake env lean Audit.lean
```

项目使用 Lean 4.36.0 和 [固定版本的数学库](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。[公理审计](https://github.com/CARL-JOSEPH-LEE/helmholtz-superellipses/blob/078a406a1e8e811e42aadf3f80ef55d00e139c14/Audit.lean#L6-L50)逐条检查 45 条公开定理，所用公理只有命题外延性、经典选择和商类型的可靠性。上游原文件可能触发模块格式建议，不影响证明核验。论文只需单个源码文件，可用 `tectonic manuscript/main.tex` 编译。

## 作者与来源

Zhongshu Li · [Our Goldbach Community](https://www.goldbach.tech/) · [研究者标识](https://orcid.org/0009-0000-8241-0182)

该预印本于 2026 年 12 月 30 日在 Hexagon 公开，采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。仓库代码采用 [Apache 2.0](LICENSE) 许可。引用 Lean 证明时请注明所用的提交哈希。

感谢社区提供公开验证与存档，以及 Lean 和数学库的开发者。研究、证明形式化、文献检索和论文撰写广泛使用了 OpenAI Codex。原始证明和配套代码的出处见[来源说明](NOTICE)。

## Palomar 核验版本

本分支将论文配套代码迁移到 Lean 模块系统。上文的历史链接、文件哈希及原样保留的说明均对应[迁移前的版本](https://github.com/CARL-JOSEPH-LEE/helmholtz-superellipses/tree/e7e1699ba7cd11580157cecd79fb91e8cb459296)。

核验范围见[独立命题](Challenge.lean)、[证明入口](Solution.lean)和[来源与范围说明](formalization.yaml)。命题文件按核验规范留空。证明入口单独导入已证明的模块，不导入命题文件。

```sh
lake exe cache get
lake build Challenge Solution
```
