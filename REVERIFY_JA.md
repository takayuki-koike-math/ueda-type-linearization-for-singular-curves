# Round 85 の再検証

リポジトリのルートで実行します。ソースと公開資料の SHA-256 を照合するだけなら、Python 3.10 以降で次を実行できます。ネットワーク接続は不要です。

```sh
python3 verify_publication.py --integrity-only
```

## 新しい作業コピーで全体を検査する

Linux または WSL で、Git と Elan を用意してください。

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
python3 verify_publication.py --fetch-cache --require-clean
```

`--fetch-cache` は mathlib のキャッシュを取得します。`--require-clean` は、開始時に論文側の 2 プロジェクトの `.lake/build` がないことを確認します。いずれも省略できます。既存のビルドを更新する場合は `python3 verify_publication.py` を実行してください。`verify.py` も同じ検証を起動します。

- ANNS は [v0.57.0 のコミット](https://github.com/takayuki-koike-math/anns-lean/tree/edf3c31f61e1a49cb22970c746db82ac55ab1f6c) に固定しています。mathlib は `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` です。再現には同梱の `lake-manifest.json` を使います。
- 全体の検査では `SiegelMajorant` と `UedaTypeLinearization` の計 616 モジュールをビルドし、12 件のルート検査と 5 件の追加検査を実行します。旧定理の仮定を確認する検査も含みます。旧定理に対する A03、A04 の表示は [今回の最終定理の入力](ASSUMPTIONS2_STANDARD_JA.md) とは別です。
- ソースと一致するビルドがある場合は `python3 verify_publication.py --audit-only` でビルドを省略できます。このオプション自体は、古いコンパイル済みファイルとソースとの対応を保証しません。ソース変更後は先に再ビルドしてください。
- 各実行の記録は `publication_verification_runs/` の下に作成されます。成功時の `RESULT.json` は `state` が `PASSED` で、全コマンドの終了コードが 0 です。`verification/round84/verify_additions.py` は当時の構成を再現するための履歴資料です。

## 4 定理の型を確認する

```sh
cd LeanProjects/UedaTypeLinearization
lake build UedaTypeLinearization.ANNS.UedaRiemann
lake env lean AuditANNSFinal.lean
```

[型検査の出力](verification/round85/UedaTypeLinearization_AuditANNSFinal.log) と [今回の検証範囲](PUBLICATION_VERIFICATION_JA.md) を参照してください。
