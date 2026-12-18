# 論文の最終定理に必要な仮定（Round 85）

[定理 1.1・1.2 の各 2 版](FORMALIZATION_INDEX_JA.md)で、呼び出し側が別に証明を与えるべき標準定理は 0 件です。複素曲面、コンパクト連結な被約解析曲線、法束の表示とユニタリ平坦性は引き続き仮定します。1.1 では法束の有限位数性、1.2 では曲線の局所既約性と指定した Picard 計量での Diophantine 条件も必要です。

## A03 は元の型全体を証明

[ANNS v0.57.0](https://github.com/takayuki-koike-math/anns-lean/tree/edf3c31f61e1a49cb22970c746db82ac55ab1f6c) に含まれる Oka ライブラリから、[論文側の構造層と連接性の定義で Cartan B を証明](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaCartan.lean)しました。`Ueda.Background.cartanTheoremB_from_anns` は、複素 2 次元の Stein 開領域上の任意の連接解析層について、すべての正次数のコホモロジーの消滅を与えます。

## A04 は定理 1.2 に必要な範囲で解決

[正規化（C12）](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Normalization/ProvedNormalization.lean)は Round 84 で証明しました。定理 1.2 の曲線は局所既約なので、コンパクト Riemann 面である正規化源から曲線への写像が同相になります。`ANNS.Riemann.compact_riemann_triangulable` で正規化源を三角形分割し、[曲線に移す](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/CurveBridge.lean)ことで、必要な計量とユニタリ類の表示を構成します。定理 1.1 には三角形分割を使いません。

元の A04 は局所可約な曲線を含むすべてのコンパクト被約解析曲線に関する命題です。この一般形は未証明です。[従来の上田評価の補題](UEDA_PROOF_JA.md)には A04 を取るものが残っています。

## 検査の範囲

[型の比較と公理検査](LeanProjects/UedaTypeLinearization/AuditANNSFinal.lean)では、Round 84 の Cartan B の引数に証明を代入し、1.2 の A04 の引数を除いた型と、今回の各最終定理の型を比較します。Lean の論理公理については、`propext`、`Classical.choice`、`Quot.sound` だけを許容します。[外部入力の一覧](ASSUMPTIONS2_STANDARD_JA.md)も参照してください。
