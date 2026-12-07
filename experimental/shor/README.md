# Shor の位数発見確率を順序円分環で評価する

このプロジェクトは Lean 4.35.0 で実行できる。外部パッケージの依存はゼロで、Mathlib を使わない。
同梱の Shor-Order-Proof.pdf が数式による証明と、R∞ の実部分への適用を述べる。

## 検証方法

展開したディレクトリで以下を実行する。

```sh
lake build
bash replay.sh
```

後者は空の一時ディレクトリで全ソースを再検査し、公理依存を表示してから、小さな数値例を実行する。
検証ログは results.txt に収録。今回の主定理は propext、Classical.choice、Quot.sound に依存する。
実解析、未証明の公理宣言、sorry、native_decide は使用しない。

## 結果

主定理は [Shor/Probability.lean](Shor/Probability.lean) の `Shor.Cyclo.shor_probability`。
論文表記の Q = 2^M に対し、Lean では M = m+1 として正の幅を表す。N > 1、gcd(a,N) = 1、
N² ≤ Q のとき、最小位数 r と、位数 2Q の位相の実部・虚部を構成する。
測定語ごとの Born 式が非負で、総和が 1 となり、連分数の後処理が最小位数 r を返す確率 P について

- 4 r P ≥ φ(r) (1 − r/Q)²
- 16 r P ≥ φ(r)

を証明する。1/r は一般には二冪円分環に属さないため、分母を払った式にしている。
さらに [Shor/FactorProbability.lean](Shor/FactorProbability.lean) の `shor_split_probability` では、r が偶数かつ a^(r/2) mod N ≠ N−1 なら、後処理 `factorFromMeasurement` が因子対を返す確率にも最初の下界が成り立つことを示す。`splitBins_sound` は返った二つの因子がともに非自明で積が N であることを保証する。成功事象の定義は未知の位数を参照しない。

対象は固定した底での理想的な一回の試行である。ランダムな底の成功割合、再試行の停止、完全な素因数分解の成功率は異なる主張である。

## どの構造を前提にしているか

- 型 R は Lean の線形順序可換環。Tower R は 2h = 1、t₀ = 0、tₙ₊₁² = 2+tₙ、tₙ₊₁ > 0 だけを持つ。三角関数の性質、弦評価、確率評価は仮定していない。
- `fromRoots` は正の元の平方根を供給する周囲の環と 1/2 から Tower を作る。PDF 第 2 頁では実閉包の存在を用いて、R∞ の具体的な共役固定環との同一視を紙上で示した。Lean で実閉体の存在定理を構築してはいない。
- `RealWord.lessEq` は整数の入れ子の組と二冪分母から比較する実行可能な関数。表現は非一意で、相互に ≤ となるものを同じ値とする。`lessEq_spec` はこの比較が任意の Tower の順序に一致することを証明する。
- `probabilityWord_spec` はこの表現で計算される値が成功確率に一致することを保証する。`checkBound_ok` は下界を検査する整数比較が成功することを示す。参照実装は大きな幅では高コストになる。一般証明は個別の回路や測定語の数値的な列挙で得たものではない。

## ソース案内

| ファイル | 検証内容 |
|---|---|
| PhaseOrder, Dyadic, Radicals | 正の平方根列から位相を構成。中点恒等式による弦の下界。 |
| Compare, RealOrder | 二次拡大上の積と符号の再帰、異なる精度・異なる二冪分母での比較。 |
| PhaseSum, BlockBound | 位相回転と二乗ノルム、各等差数列についての評価。 |
| Mass, Normalize | 良好語の和、半回転による指標直交性、総質量 Q²。 |
| Probability | 作業出力の同値条件、Born 確率、二つの成功確率下界。 |
| FactorProbability | 因子対を返す事象の定義、正しさと確率下界。 |
| Certificate, OrderTests | 整数座標での Chebyshev 漸化式、比較関数との接続とテスト。 |
| GoodBins, Legendre, Recovery, OrderBounds | 前回の離散部分。良好語からの厳密な位数復元。 |

CheckExample.lean は N=3、a=2、r=2、Q=16 で P=1/2 を実行検査する。
これは一般定理と分離した回帰テストである。

元の GitHub 版への対応表 upstream.csv と前回の範囲を記した Discrete-notes.md は履歴資料。
前回そこで未完了とした確率下界・分布の正規化については今回の主定理を参照。
このプロジェクトは Qleisli のネイティブな RInfScalar や .qli の実装との対応を検証するものではない。
