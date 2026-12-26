# 再ビルドと検証

現在の構成では、リポジトリ直下の `UedaSupplement` が論文の入口です。共通の証明コードは固定した ANNS から読み込みます。以下のコマンドは、すべてリポジトリ直下で実行します。

## ファイルの整合性だけを検査する

Python 3.10 以降を使います。依存ライブラリのダウンロードは不要です。

```sh
python3 verify_publication.py --integrity-only
```

これは記録された整合性情報との照合です。Lean による型検査や証明の検査を実行するものではありません。

## Lean でビルドし、公開定理を検査する

Linux または WSL で、Git、Python、Elan を用意してください。

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
python3 verify_publication.py --fetch-cache
```

`--fetch-cache` は mathlib のビルドキャッシュを取得するための指定です。必要なキャッシュを既に用意している場合は `python3 verify_publication.py` を実行します。ライブラリのビルドだけなら、次のコマンドを使います。

検証スクリプトは、環境変数 `LEAN_NUM_THREADS` が指定されていない場合、メモリ使用を抑えるため `1` を設定します。初回ビルドでは、形式的近傍を扱う一部のモジュールに長い時間と多くのメモリを要する場合があります。

```sh
lake build UedaSupplement
```

検証用スクリプトは、ソースの照合後に `lake build UedaSupplement` を実行し、続いて [Verification/Audit.lean](Verification/Audit.lean) を用いて公開定理の型と公理依存を調べます。[Verification/Origins.lean](Verification/Origins.lean) では、共有モジュールのソースとコンパイル済みファイルが固定した ANNS の場所から読み込まれること、および同名の旧コピーが検索パスに混在しないことを検査します。単に `lake build` が成功することと、公開定理の型を以前のものと比較することは、別の確認です。

各実行の結果とログは `publication_verification_runs/<timestamp>/` に保存されます。その実行の `RESULT.json` を確認してください。[今回の差分検証](Verification/ANNS_089.json)は共有820ファイルの一致を確認してコンパイル済みの依存先を再利用しました。[過去の CI](Verification/RESULT.json) と[当時の初回ビルド](Verification/INITIAL_BUILD.json) は ANNS v0.87.0 の記録です。

### 依存の向きの確認

`verify_publication.py` は Lean の実行時に [共有ソースの一覧](Verification/MIGRATION.json) とファイルのハッシュを照合します。定理の読み込み元 `UedaTypeLinearization.ANNS.UedaRiemann` からたどる820本は、論文由来の554本、Oka の199本、ANNS の67本です。これらの間で循環がなく、一覧の外で直接参照するモジュールは Init と Mathlib に限られることを確認します。特異曲線の証明では、滑らかな曲線への応用や ANNS の `docs/papers/` にある論文併用例を読み込みません。

移管前からのソースの対応も調べる場合は、上の検証を実行してから `python3 scripts/check_migration.py` を実行してください。履歴を省略して取得した場合は、先に `git fetch origin 93f9337745c16a3e8a3b735a3163d0e5160443fc` を実行します。

## 論文側と ANNS を新規にビルドする場合

新しい作業コピーで、論文側と ANNS の既存のビルド成果物を使わずに検証を始める場合は、次を実行します。

```sh
python3 verify_publication.py --fetch-cache --require-clean
```

`--require-clean` は、開始時に `.lake/build` と `.lake/packages/anns/.lake/build` が存在しないことを確認します。mathlib のキャッシュは利用できます。この指定は、Lean 自体や mathlib 全体をソースから新規に構築することを意味しません。既存の作業コピーでビルドを更新する場合は、`--require-clean` を付けずに実行してください。

## 固定している環境

| 対象 | 固定値 |
| --- | --- |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| ANNS | `113fc6c5c06e11cce6272a2432dfe3c3284423e9`（v0.89.0） |
| mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

依存先はリポジトリの Lake 設定と manifest に従います。再現するときに `main` の最新状態や別のリリースへ置き換えないでください。現在の ANNS は `UedaTypeLinearization` モジュールも提供するため、旧版の独立した同名パッケージを同じ Lake プロジェクトへ追加する必要はありません。

## 何を確認するか

公開する4つの入口は次のとおりです。

```lean
import UedaSupplement

#check UedaSupplement.theorem_1_1
#check UedaSupplement.theorem_1_1_arbitrary
#check UedaSupplement.theorem_1_2
#check UedaSupplement.theorem_1_2_arbitrary
```

従来の `Ueda.Manuscript` 名前空間にある元の定理も利用できます。検証では次を区別します。

- 新しい短い名前と元の定理の型が対応すること。
- 元の公開定理の比較で使っていた、証明済み Cartan B の適用と定理 1.2 の A04 引数の除去が維持されること。
- 主要定理の公理依存が `propext`、`Classical.choice`、`Quot.sound` の範囲に収まること。
- 実際に使う共有ソースが固定した ANNS に由来し、旧コピーが検索パスに混在しないこと。

検証の対象、コマンド、終了状態は、実行によって得られた記録を確認してください。この手順書自体はビルド成功を証明する記録ではありません。

## 保守時にソース一覧を更新する

ソースや文書を意図して変更し、その変更内容を確認した後に限り、保守用スクリプトでハッシュ一覧を更新します。

```sh
python3 scripts/update_manifest.py
python3 verify_publication.py --integrity-only
python3 verify_publication.py --fetch-cache
```

`update_manifest.py` は現在のファイルのハッシュを `SOURCE_MANIFEST.json` に記録します。変更の正しさを判断したり、Lean の証明を検査したりする処理ではありません。予期しない整合性エラーが出た場合は、一覧を書き換えて済ませず、どのファイルがなぜ変わったかを先に確認してください。意図した変更であっても、ハッシュの更新後は通常のビルドと監査を実行して、その結果を別に記録します。

## 以前の公開版を再現する

旧版はコミット `93f9337745c16a3e8a3b735a3163d0e5160443fc` に固定しています。[履歴の案内](history/README.md)から、その版の全ソース、依存先、検証記録と手順をたどれます。

旧版の `LeanProjects/` 内の2プロジェクトや旧オプションを使う場合は、保存版を別の作業ディレクトリに checkout して、[当時の手順](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/93f9337745c16a3e8a3b735a3163d0e5160443fc/REVERIFY_JA.md)に従ってください。旧版の記録にある616モジュールの検査は旧構成についての結果であり、新しい `UedaSupplement` の検査範囲や実行結果を表す数字ではありません。
