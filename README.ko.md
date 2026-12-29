<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/readme/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="./assets/readme/hero-light.svg">
    <img src="./assets/readme/hero-light.svg" width="100%" alt="cubrid-dev2-btree-radix-sort-lean-verification: CUBRID B-tree radix sort 설계를 Lean 4로 검증한 저장소">
  </picture>
</p>

<p align="center"><a href="./README.md">English</a> · <strong>한국어</strong></p>

CUBRID B-tree index build의 radix sort 설계(`radix.html`)를 Lean 4로 검증하는 저장소입니다. **판정: MSD 정렬의 핵심 구조는 조건부로 올바르지만, HTML 전체 설계가 검증된 것은 아닙니다.** 실행 가능한 Lean 명세와 일반 정리 증명을 작성했으며, 원문의 메모리 비율 주장에는 반례가 있고 정렬 결과에 영향을 주는 세 가지 구현 규칙은 명세를 더 분명히 해야 합니다.

## 동작 방식

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/readme/how-it-works-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="./assets/readme/how-it-works-light.svg">
    <img src="./assets/readme/how-it-works-light.svg" width="100%" alt="radix.html 설계가 Radix/ 아래 6개 Lean 4 모듈로 모델링되고 verify.sh, lake build, Main.lean 실행 검사, ProofAudit.lean 공리 감사로 검증되는 아키텍처 다이어그램">
  </picture>
</p>

`radix.html`의 규칙은 Lean 4.24.0과 `Std`만 써서 `Radix/` 아래 6개 모듈(`Domain`, `Encoding`, `Memory`, `Core`, `Protocol`, `Counterexamples`)로 옮겼습니다. `./verify.sh`는 먼저 `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`가 섞였는지 검사한 뒤 `lake build`로 커널 증명을 확인하고, `Main.lean`(`radix_checks`)의 28개 회귀 검사와 `ProofAudit.lean`의 49개 정리 공리 감사를 실행해 `sorryAx` 의존성이 없음을 확인합니다.

## 빠른 시작

Lean 4.24.0(`lean-toolchain`)만 필요합니다. Mathlib나 외부 패키지는 쓰지 않습니다.

```bash
export PATH="$HOME/.elan/bin:$PATH"
./verify.sh
```

단계별로 따로 실행하려면:

```bash
lake build
lake exe radix_checks
lake env lean ProofAudit.lean
```

2026-10-15 검증 결과: 전체 `lake build` 성공, 실행 검사 **28개 PASS**, 정리 **49개 공리 의존성 확인**(표준 공리 `propext`, `Classical.choice`, `Quot.sound`만 사용, `sorryAx` 없음), `bash -n verify.sh` 통과, `radix.html` SHA-256 일치 확인.

## 모듈과 핵심 정리

`radix.html`의 "거절 -> compare sort"는 지원하지 않는 domain에 대한 fallback이며, radix sort 자체를 쓰지 않는다는 뜻이 아닙니다. §2.5와 §8의 분기 규칙은 다음과 같습니다.

| 입력/설정 | 처리 |
|---|---|
| `index_sort_method = compare` | compare sort |
| `auto` 또는 `radix`, 지원되는 단일 key domain | radix sort |
| 지원되지 않는 단일 key domain | compare sort |
| 복합키의 첫 column부터 지원하지 않음 | run 전체를 compare sort |
| 복합키의 앞쪽 column은 지원, 뒤쪽은 미지원 또는 누적 64 word 초과 | 앞쪽은 radix; 같은 prefix 묶음 안에서 나머지는 comparator |

아래 반례는 지원하지 않는 domain을 억지로 radix로 정렬한 결과가 아닙니다. 허용된 입력에서 불명확한 규칙을 특정 방식으로 구현했을 때 생기는 실패를 따로 기록했으며, 원문 `radix.html`은 수정하지 않았습니다.

| 파일 | 대응하는 원문 | 증명 또는 명시적 경계 |
|---|---|---|
| [Core.lean](Radix/Core.lean) | §3·5·6: 256 bucket MSD, cutoff, insertion sort, OID/미지원 suffix 마무리 | 임의의 유한 입력과 cutoff에서 permutation과 sortedness 증명 |
| [Core.lean](Radix/Core.lean) | §5.1·9.4: 전체 comparator 한방향 shortcut, 도착 순서 | shortcut 안전성; 입력 내 comparator가 반대칭이면 comparison sort와 결과 일치, 도착 순서 독립 |
| [Encoding.lean](Radix/Encoding.lean) | §7: signed 변환, DESC complement, big-endian word, IEEE zero, OID 재배치 | signed 변환·complement 역순·2-byte word·OID volume/page/slot 순서 일반 증명; IEEE ±0 및 일부 값의 구체적 증명 |
| [Encoding.lean](Radix/Encoding.lean) | §8: column 순서, column별 ASC/DESC, NULL, 최종 OID | 각 column의 고정 길이 byte 열과 NULL tag를 연결한 의미 모델의 정렬 정확성 |
| [Memory.lean](Radix/Memory.lean) | §4: record alignment, slot/word 예약, capacity, stack 상한 | accept/reset의 capacity 보존; 크기·깊이 조건에서 stack 수식 도출; 0.62% 비율 주장 반례 |
| [Protocol.lean](Radix/Protocol.lean) | §2: init/reserve/accept/sort/next/reset | count/capacity 및 출력 conservation 불변식; 모두 읽은 결과의 정렬·record 보존 |
| [Domain.lean](Radix/Domain.lean) | §2.5·7.2·7.4·8.2: type family별 길이·거절, 64-word prefix | 실행 가능한 domain plan; 복합키 prefix의 word 합이 예산을 넘지 않는다는 일반 증명 |
| [Counterexamples.lean](Radix/Counterexamples.lean) | 구현 해석상 문제 | 실패하는 입력이 존재한다는 커널 검증 정리 |
| [Main.lean](Main.lean) | §9 일부 경계 입력 | 실행 시 comparison sort와 결과 비교 |

핵심 정리는 다음과 같습니다.

- `msd_perm`: record 유실이나 중복 생성이 없으며, 기존 중복도 개수 그대로 보존합니다.
- `msd_sorted`: encoded byte 순서와 tie comparator 순서로 정렬됩니다.
- `msd_correct_for_comparator`: **encoding이 실제 comparator와 같다는 조건**을 만족하면 실제 comparator로도 정렬됩니다.
- `msd_eq_comparisonSort`, `msd_arrival_independent`: comparator가 입력 record들을 구분하면 comparison sort와 결과가 완전히 같고 도착 순서에 영향받지 않습니다.
- `leBy_append`: word/column 경계로 나눠 비교해도 digit을 연결한 비교와 같으며, 미지원 suffix comparator fallback도 이 방식으로 연결합니다.
- `skip_constant_byte`, `equal_digits_use_tie`: 같은 byte를 건너뛰거나 key를 다 읽은 뒤 OID/suffix 비교로 넘어가도 논리적으로 안전합니다.

이 모델에서 `collect`는 각 bucket의 stable filter 결과를 byte 순서대로 연결합니다. 이는 histogram -> prefix sum -> stable scatter가 충족해야 할 **의미 명세**이며, C/C++ 배열 scatter 코드 자체를 증명한 것은 아닙니다.

## 확인한 문제와 명세 보완점

| 원문 | 판정 | 수정 또는 명확히 할 규칙 |
|---|---|---|
| §4.3: stack은 buffer의 0.62% 이하 | 수식에 대한 확정 반례 | 추가 root entry를 포함한 byte 수를 사용한다. 고정 비율 주장은 최소 buffer 크기 같은 전제가 필요하다. |
| §7.1 DESC complement와 §6.2 DESC 비교 반전 | 같은 encoded word에 둘 다 적용하면 오정렬 | encoded word는 요청 방향으로 이미 변환했으므로 unsigned 오름차순으로 비교한다. OID는 항상 오름차순이다. |
| §5.1: 첫 word 생성 뒤 한방향이면 종료 | 검사 대상이 첫 word/key뿐이면 오정렬; 전체 comparator면 안전 | 첫 word가 같으면 남은 key와 OID까지 비교한다. 내림차순 run을 뒤집을 때도 OID를 포함한 전체 역순을 확인한다. |
| §7.1 domain 고정 길이와 §7.2 VARBIT "값 byte를 8 단위로 올림 + 8" | 값별로 count word 위치가 달라지면 오정렬 | domain 최대 byte 수로 data 영역 길이와 count word 위치를 고정한다. §7.1을 따르려 했다면 §7.2 표 문구를 고친다. |

1. **0.62% 반례.** buffer 4,096 byte, context 56 byte, 최소 record footprint 40 byte, 최대 record 수 100, key 길이 8이면 stack entry는 `1 + min(255 * 8, 100 / 65) = 2`입니다. 전체는 `56 + 32 + 100 * 40 = 4,088` byte로 들어가지만 예약 stack은 `32 / 4,096 * 100 = 0.78125%`입니다. `stack_percentage_counterexample`이 이 산술을 증명합니다. 일반적으로 성립하는 상한은 `stack_bytes <= 16 + 16 * floor(N / 65)`입니다. 작은 buffer가 실제 제품 설정에서 허용되는지는 별도 문제이나 원문의 비율 도출에는 그 전제가 없습니다.
2. **DESC 중복 반전.** `1`과 `2`를 한 byte로 complement하면 `254`, `253`이 됩니다. unsigned 오름차순으로 정렬하면 DESC `[2, 1]`을 얻는데, 비교 방향까지 반전하면 `[1, 2]`로 돌아갑니다. `descending_double_reversal`이 두 처리를 겹친 해석을 반박합니다. 실제 구현이 경로별로 변환을 분리했다면 구현 버그라는 뜻은 아닙니다.
3. **첫 word 및 OID를 생략한 shortcut.** 같은 첫 word 뒤에 suffix `9, 2`가 있는 입력은 첫 word만 보면 정렬돼 보이지만 전체 key는 역순입니다. key가 같고 OID가 `[2, 1]`이어도 key 검사만으로는 멈출 수 없습니다. key가 `[2, 2, 1]`, 앞 두 OID가 `[1, 2]`인 입력을 통째로 뒤집으면 같은 key의 OID가 `[2, 1]`이 됩니다. 각각 `first_word_shortcut_unsound`, `key_only_shortcut_unsound`, `reverse_equal_keys_unsound`로 증명했습니다. 모델의 안전한 shortcut은 전체 comparator를 검사하며 MSD 본체와 따로 증명했습니다.
4. **움직이는 VARBIT count word.** domain에 최대 9 byte가 허용될 때 `short = [0x01]`, `long = [0x01, 0, 0, 0, 0, 0, 0, 0, 0]`을 비교합니다. 값별로 8-byte 올림을 하면 short의 두 번째 word는 count `1`, long의 두 번째 word는 data `0`이 되어 long이 먼저 옵니다. 둘 다 data 영역을 domain 기준 16 byte로 고정하고 그 뒤에 count를 두면 short가 먼저 옵니다. `moving_count_word_unsound`가 두 결과를 함께 증명하며, `planDomain`은 고정 위치 해석을 채택했습니다.

VARBIT의 count가 bit 수가 아니라 byte 수라는 점은 문제로 판정하지 않았습니다. 로컬 CUBRID `4adcd409072b189f5d965bde5750c53176d90de0`의 `src/object/object_primitive.c:14031` 부근 `mr_data_cmpdisk_varbit`은 bit 길이를 byte 길이로 바꿔 `varbit_compare`에 넘기고, `src/query/string_opfunc.c:8672`의 비교는 공통 byte 비교 뒤 byte 길이를 비교합니다. 이는 해당 revision의 보조 확인이며 Lean에서 C++ 함수를 연결해 증명한 것은 아닙니다.

## 증명 범위와 남은 검증 과제

`pending_mass_bound`는 모든 pending range가 65개 이상이고 서로 겹치지 않아 총 record 수가 `N` 이하라면 `pending <= floor(N/65)`임을 증명합니다. `pending_depth_bound`는 DFS가 byte 깊이마다 최대 255개 sibling을 보관할 때 깊이 상한을 증명하고, `stackEntries_sufficient`가 두 상한을 합칩니다. 실제 mutable stack이 이 불변식을 유지하는지는 별도 refinement 과제입니다.

최대 record 수가 "stack 아래 공간"에 의존하는 원문 수식에는 계산 순서가 없습니다. 모델은 비순환 보수 대안 `(buffer - context) / min_footprint`를 사용하고, stack 예약 후 실제 record 수를 과소평가하지 않음을 증명합니다. `min_footprint`가 모든 저장 형식에서 유효한 하한인지, `init` 공간이 부족할 때 어떻게 처리할지는 구현에서 정해야 합니다.

아직 증명하지 **않은** 범위:

- CUBRID의 실제 type encoder와 comparator의 순서 일치(collation table, trailing-space 설정, fixed/floating NUMERIC 정규화와 저장 형식, IEEE NaN 정책, IEEE 전체 실수 순서).
- `fixedNumeric`의 precision -> magnitude byte 수 경계(HTML에 가능한 크기만 있어 모델에 명시적으로 입력).
- MIDXKEY의 실제 NULL bitmap, offset 255 sentinel, `key_off`, host endian decoding(모델은 이미 읽어 낸 column 값을 받으며 NULL 선분배는 별도 tag 순서로 표현).
- immutable list/byte 함수에서 mutable home/spare 배열, slot과 word 동시 이동, histogram/prefix-sum 주소 계산, lazy word cache reload, OR/AND varying-byte mask, 실제 DFS 실행으로의 refinement.
- thread stack 사용량, 동적 할당 부재, 32-bit overflow, `std::sort` 구현과 성능, 병렬 worker 일관성, temp file/merge/leaf build 통합. Lean 실행 자체는 list를 할당하므로 무할당 구현이 아닙니다.

이 결과를 "실제 CUBRID 구현 또는 HTML의 모든 요구사항이 완전히 증명되었다"는 근거로 쓰면 안 됩니다. **정렬 핵심의 조건부 정확성과 원문 보완 지점**을 확인한 결과입니다.

## 검증 입력, 출처, 라이선스

실행 회귀 검사는 run 크기 `0, 1, 2, 63, 64, 65, 130, 512`, ASC/DESC/NULL 조합과 역순 도착, 같은 key/섞인 OID, 17-byte 공통 prefix, 미지원 suffix fallback, 64-word 경계, 거절 경계, record overflow를 포함합니다. 구체적 실행 검사와 모든 유한 입력에 대한 증명은 별도 근거입니다.

- 원문 설계: [radix.html](radix.html) (SHA-256 `a5d2a8f743c0527f901365801b399c993b963f83a63e1ca0edb2a10419322e08`).
- 재생성 가능한 `.lake/` build 출력은 `.gitignore`로 제외하며, 추적 항목은 work-tracker **377**입니다.
- 라이선스: 저장소에 별도의 `LICENSE` 파일이 없습니다.
