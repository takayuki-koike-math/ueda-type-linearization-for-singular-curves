# 論文補助資料の検証記録　Round 85

2026年12月19日（日本時間）に、[Round 84 の公開コミット](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/commit/0409621b26163ebdd4a39d6f710a0d99fa247510) を基に検証しました。固定した ANNS は [v0.57.0](https://github.com/takayuki-koike-math/anns-lean/commit/edf3c31f61e1a49cb22970c746db82ac55ab1f6c) です。

## 最終定理の確認

[4 件の型比較](verification/round85/UedaTypeLinearization_AuditANNSFinal.log) に合格しました。[検査コード](LeanProjects/UedaTypeLinearization/AuditANNSFinal.lean) は旧定理の型に証明済みの Cartan B を用いて構成した `SurfaceCartanCore` を代入します。定理 1.2 では A04 の型と、それに後続の型が依存しないことを確認して引数を除きます。その結果と、[各最終定理](MANUSCRIPT_MAPPING.md) の型が Lean で定義的に等しいことを検査しました。通常版と任意の延長 `L` を指定する版の両方について、幾何学的・算術的仮定と結論を維持しています。

A03 は論文側の元の型全体について証明しました。定理 1.2 では局所既約性により正規化源から対象曲線に分割を移せるので、三角形分割の外部入力が不要です。局所可約な曲線も含めた A04 の一般形は未証明です。[残存入力一覧](ASSUMPTIONS2_STANDARD.json) の対象は今回の 4 定理です。

[論文側の全 616 モジュールの公理検査](verification/round85/AuditAllSources85.log) は非公開名を含む 12,931 宣言を対象とし、許容した `propext`、`Classical.choice`、`Quot.sound` 以外の公理は検出しませんでした。最終 4 定理の公理も個別に検査しました。Lean の型と証明の検査に加え、原稿との数学的な対応は別途吟味できます。

## 検証環境と再利用

- Lean は `4.37.0-rc1`、mathlib は `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` です。隔離した作業コピーで `lake update anns` を実行し、ANNS のコミットと Git ツリーを照合しました。既存の Git 依存先 9 件のコミットは不変です。
- 同じソースのビルド成果を再利用しました。ANNS 5,587 モジュール、Oka 3,229 モジュールについて、公開版とのソースの一致とコンパイル済みファイルの存在を確認しました。論文側は 607 モジュールのソースを照合し、接続用 6 モジュール、`UedaTypeLinearization`、`SiegelMajorant.Basic`、`SiegelMajorant` の計 9 モジュールを Lake の検索パス上でコンパイルしました。全依存先のクリーンビルドやカーネルの一括再検査は行っていません。
- `python3 verify_publication.py --audit-only` を実行しました。Lean の版の確認、12 件のルート検査、5 件の追加検査の計 18 コマンドはすべて終了コード 0 でした。実行前後にマニフェストと依存先のリビジョンを照合しました。別途、[README の例](verification/round85/README.log) と [ルートの import](verification/round85/Root.log) で 4 件の `#check` が通りました。
- [ソース一覧](SOURCE_MANIFEST.json) の 635 項目のうち Lean ファイルは 628 件です。Round 84 の Lean ファイルのうち 620 件は変更がなく、従来のルートに新しい import を追加しました。[公開資料一覧](PUBLICATION_MANIFEST.json) は自身を除く公開ファイルを収録します。

[機械可読の検証結果](verification/round85/RESULT.json) · [検査の再現方法](REVERIFY_JA.md) · [Round 84 当時の記録](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/0409621b26163ebdd4a39d6f710a0d99fa247510/PUBLICATION_VERIFICATION_JA.md)
