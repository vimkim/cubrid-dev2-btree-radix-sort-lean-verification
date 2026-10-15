# cubrid-dev2-btree-radix-sort-lean-verification

CUBRID B-tree index build의 radix sort 설계(`radix.html`)를 Lean 4로 검증하는 프로젝트다.

**판정: MSD 정렬의 핵심 구조는 조건부로 올바르다. HTML 전체 설계가 검증된 것은 아니다.** 실행 가능한 Lean 명세와 일반 정리의 증명을 작성했다. 원문의 메모리 비율 주장은 반례가 있고, 정렬 결과에 영향을 주는 세 가지 구현 규칙은 명확히 해야 한다.

HTML의 “거절 → compare sort”는 지원하지 않는 domain에 대한 fallback이다. radix sort 전체를 사용하지 않는다는 결론은 아니다. §2.5와 §8의 선택은 다음과 같다.

| 입력/설정 | 처리 |
|---|---|
| `index_sort_method = compare` | compare sort |
| `auto` 또는 `radix`, 지원되는 단일 key domain | radix sort |
| 지원되지 않는 단일 key domain | compare sort |
| 복합키의 첫 column부터 지원하지 않음 | run 전체를 compare sort |
| 복합키의 앞쪽 column은 지원, 뒤쪽은 미지원 또는 누적 64 word 초과 | 앞쪽은 radix; 같은 prefix 묶음 안에서 나머지는 comparator |

아래 반례는 지원되지 않는 domain을 억지로 radix로 정렬한 결과가 아니다. 허용된 입력에서 불명확한 규칙을 특정 방식으로 구현했을 때 생기는 실패를 구분해서 기록했다. 원문 HTML은 수정하지 않았다.

**재현**

Lean 4.24.0과 해당 배포판의 `Std`만 사용한다. Mathlib나 별도 패키지는 필요하지 않다.

```bash
export PATH="$HOME/.elan/bin:$PATH"
./verify.sh
```

개별 실행:

```bash
lake build
lake exe radix_checks
lake env lean ProofAudit.lean
```

`lake build`가 정리의 증명을 Lean 커널로 검사한다. 실행 파일은 별도의 구체적인 회귀 검사를 수행한다. `ProofAudit.lean`은 증명의 공리 의존성을 출력한다. 허용된 의존성은 Lean의 표준 `propext`, `Classical.choice`, `Quot.sound`이고, 미완성 증명이나 사용자 정의 공리는 없다. `native_decide`도 사용하지 않는다.

2026-10-15 검증 결과: 전체 build 성공, 실행 검사 **28개 PASS**, 정리 **49개 공리 의존성 확인**, `sorryAx` 의존성 없음. `bash -n verify.sh`와 원본 HTML의 SHA-256 일치도 확인했다.

**코드와 원문 대응**

| 파일 | 대응하는 논리 | 증명 또는 명시적인 경계 |
|---|---|---|
| [Core.lean](Radix/Core.lean) | §3·5·6: 256 bucket MSD, cutoff, insertion sort, OID/미지원 suffix 마무리 | 임의의 유한 입력과 cutoff에서 permutation과 sortedness 증명 |
| [Core.lean](Radix/Core.lean) | §5.1·9.4: 전체 comparator를 사용하는 한방향 shortcut, 도착 순서 | shortcut의 안전성; 입력 내 comparator가 반대칭이면 comparison sort와 정확히 같은 결과, 도착 순서 독립 |
| [Encoding.lean](Radix/Encoding.lean) | §7: signed 변환, DESC complement, big-endian word, IEEE zero, OID 재배치 | signed 변환·complement 역순·2-byte word·OID volume/page/slot 순서 일반 증명; IEEE ±0 및 일부 값의 구체적 증명 |
| [Encoding.lean](Radix/Encoding.lean) | §8: column 순서, column별 ASC/DESC, NULL, 최종 OID | 각 column의 고정 길이 byte 열과 NULL tag를 연결한 의미 모델의 정렬 정확성 |
| [Memory.lean](Radix/Memory.lean) | §4: record alignment, slot/word 예약, capacity, stack 상한 | accept/reset의 capacity 보존; 크기·깊이 조건으로부터 stack 수식 도출; 비율 주장 반례 |
| [Protocol.lean](Radix/Protocol.lean) | §2: init/reserve/accept/sort/next/reset | count/capacity 및 출력 conservation invariant; 모두 읽은 결과의 정렬·record 보존 |
| [Domain.lean](Radix/Domain.lean) | §2.5·7.2·7.4·8.2: type family별 길이·거절, 64-word prefix | 실행 가능한 domain plan; 복합키 prefix의 word 합이 예산을 넘지 않는다는 일반 증명 |
| [Counterexamples.lean](Radix/Counterexamples.lean) | 아래 구현 해석상의 문제 | 실패하는 입력이 존재한다는 커널 검증된 정리 |
| [Main.lean](Main.lean) | §9의 일부 경계 입력 | 실제 실행에서 comparison sort와 결과 비교 |

핵심 정리는 다음과 같다.

- `msd_perm`: record의 유실·중복 생성이 없다. 기존 중복도 개수 그대로 보존한다.
- `msd_sorted`: encoded byte 순서와 tie comparator 순서로 정렬된다.
- `msd_correct_for_comparator`: **encoding이 실제 comparator와 같다는 조건**을 별도로 충족하면 실제 comparator로도 정렬된다.
- `msd_eq_comparisonSort`, `msd_arrival_independent`: comparator가 입력 record들을 구분할 때 정확한 결과 일치와 도착 순서 독립이 성립한다.
- `leBy_append`: word/column 경계로 나눠 비교해도 digit을 연결한 비교와 같다. 미지원 suffix comparator도 이 방식으로 연결된다.
- `skip_constant_byte`, `equal_digits_use_tie`: 같은 byte를 건너뛰거나, key를 다 읽은 뒤 OID/suffix 비교로 넘기는 것이 논리적으로 안전하다.

이 증명에서 `collect`는 각 bucket의 stable filter 결과를 byte 순서대로 연결한다. 이는 histogram → prefix sum → stable scatter가 충족해야 할 **의미 명세**다. C/C++ 배열 scatter 코드 자체를 증명한 것은 아니다.

**확인한 문제와 필요한 명세 보완**

| 원문 | 판정 | 수정 또는 명확히 할 규칙 |
|---|---|---|
| §4.3: stack은 buffer의 0.62% 이하 | 수식에 대한 확정 반례 | 추가 root entry를 포함한 byte 수를 사용한다. 고정 비율을 주장하려면 buffer 최소 크기 등 조건이 필요하다. |
| §7.1의 DESC complement와 §6.2의 DESC 비교 반전 | 두 규칙을 같은 encoded word에 모두 적용하면 오정렬 | encoded word는 요청된 방향으로 이미 변환했으므로 unsigned 오름차순 비교한다. OID는 항상 오름차순이다. |
| §5.1: 첫 word 생성 뒤 한방향이면 종료 | 검사 대상이 첫 word/key뿐이면 오정렬; 전체 comparator라면 안전 | 첫 word가 같은 경우 남은 key와 OID까지 비교한다. 내림차순 run을 뒤집을 때도 OID를 포함한 전체 역순을 확인한다. |
| §7.1의 domain 고정 길이와 §7.2 VARBIT의 “값 byte를 8 단위로 올림 + 8” | 값별로 count word 위치가 달라지는 해석은 오정렬 | domain의 최대 byte 수로 data 영역 길이와 count word 위치를 고정한다. §7.1을 따르려던 의도라면 표의 표현을 고치면 된다. |

1. **0.62% 반례.** buffer 4,096 byte, context 56 byte, 최소 record footprint 40 byte, 최대 record 수 100, key 길이 8로 두면 stack entry는 `1 + min(255 × 8, 100 / 65) = 2`다. 전체는 `56 + 32 + 100 × 40 = 4,088` byte로 들어가지만, 예약 stack은 `32 / 4096 × 100 = 0.78125%`다. `stack_percentage_counterexample`이 이 산술을 증명한다. 일반적으로 성립하는 상한은 `stack_bytes ≤ 16 + 16 × floor(N / 65)`다. 작은 buffer가 실제 제품 설정에서 허용되는지는 별도 문제이며, 원문의 무조건적인 비율 도출에는 해당 조건이 없다.

2. **DESC 중복 반전.** 1과 2를 한 byte로 보면 complement 후 254와 253이다. unsigned 오름차순이면 원래 값의 DESC인 `[2, 1]`을 얻는다. 여기서 비교 방향도 반전하면 `[1, 2]`로 돌아간다. `descending_double_reversal`은 두 처리를 겹친 해석을 반박한다. 실제 구현이 경로별로 변환을 구분한다면 그 구현의 버그라는 주장은 아니다.

3. **첫 word 및 OID를 생략한 shortcut.** 같은 첫 word 뒤에 suffix 9, 2가 있는 입력은 첫 word만 보면 정렬되어 있지만 전체 key는 역순이다. key가 같고 OID가 `[2, 1]`이어도 key 검사만으로는 종료할 수 없다. key가 `[2, 2, 1]`, 앞 두 OID가 `[1, 2]`인 입력을 통째로 뒤집으면 같은 key의 OID가 `[2, 1]`이 된다. 각각 `first_word_shortcut_unsound`, `key_only_shortcut_unsound`, `reverse_equal_keys_unsound`에 있다. 모델의 안전한 shortcut은 전체 comparator로 검사하며, MSD 본체와 별도로 증명했다.

4. **움직이는 VARBIT count word.** domain에 최대 9 byte가 허용될 때 `short = [0x01]`, `long = [0x01, 0, 0, 0, 0, 0, 0, 0, 0]`를 비교한다. 값별로 8-byte 올림을 하면 short의 두 번째 word는 count 1, long의 두 번째 word는 data 0이다. 그러면 long이 먼저 온다. 둘 다 data 영역을 domain 기준 16 byte로 고정하고 그 뒤에 count를 두면 short가 먼저 온다. `moving_count_word_unsound`은 두 결과를 함께 증명한다. `planDomain`은 이 고정 위치 해석을 채택했다.

VARBIT의 count가 bit 수가 아니라 byte 수라는 점 자체는 문제로 판정하지 않았다. 로컬 CUBRID `4adcd409072b189f5d965bde5750c53176d90de0`의 `src/object/object_primitive.c:14031` 부근 `mr_data_cmpdisk_varbit`은 bit 길이를 byte 길이로 바꿔 `varbit_compare`에 넘기고, `src/query/string_opfunc.c:8672`의 비교는 공통 byte 비교 뒤 byte 길이를 비교한다. 이는 해당 revision의 보조 확인이며, Lean에서 그 C++ 함수를 연결해 증명한 것은 아니다.

**메모리와 stack 증명의 범위**

`pending_mass_bound`는 모든 pending range가 65개 이상이고 서로 겹치지 않아 총 record 수가 N 이하라는 조건에서 `pending ≤ floor(N/65)`를 증명한다. `pending_depth_bound`는 DFS가 byte 깊이마다 최대 255개 sibling을 보관한다는 조건에서 깊이 상한을 증명한다. `stackEntries_sufficient`는 두 상한을 결합한다. 실제 mutable stack이 이 invariant들을 유지하는지는 별도 refinement 의무다.

최대 record 수가 “stack 아래 공간”에 의존하는 원문 수식에는 계산 순서가 없다. 모델은 보수적인 비순환 대안 `(buffer − context) / 최소 footprint`를 제공하고, stack 예약 후 실제 record 수를 과소평가하지 않음을 증명한다. 최소 footprint가 모든 저장 형식에서 유효한 하한인지, init에 공간이 부족할 때 어떻게 처리할지는 구현에서 정해야 한다.

**아직 증명하지 않은 부분**

Lean 명세는 설계의 정렬 의미와 용량 산술을 검증한다. 다음 항목은 전체 설계 승인에 필요한 별도 근거다.

- CUBRID의 실제 각 type encoder와 comparator의 순서 일치. 특히 collation table, trailing-space 설정, fixed/floating NUMERIC 정규화와 저장 형식, IEEE NaN 정책. IEEE 전체 실수 순서 증명은 포함하지 않았다.
- `fixedNumeric`의 precision → magnitude byte 수 경계. HTML에는 가능한 크기만 있으므로 모델에는 그 크기를 명시적으로 입력한다.
- MIDXKEY의 실제 NULL bitmap, offset 255 sentinel, `key_off`, host endian decoding. 모델은 이미 읽어 낸 column 값을 받는다. NULL 선분배는 별도 tag의 순서로 표현한다.
- home/spare 배열, slot과 word의 동시 이동, histogram/prefix-sum 주소 계산, lazy word cache reload, OR/AND varying-byte mask와 실제 DFS 실행의 refinement. 모델은 byte 함수와 immutable list로 이 결과의 의미를 표현한다.
- thread stack 사용량, 동적 할당 부재, 32-bit overflow, std::sort의 구현과 성능, 병렬 worker 일관성, temp file/merge/leaf build 통합. Lean 실행 자체는 list를 할당하므로 무할당 구현이 아니다.

따라서 이 결과를 “실제 CUBRID 구현 또는 HTML의 모든 요구사항이 완전히 증명되었다”는 근거로 사용하면 안 된다. **정렬 핵심의 조건부 정확성과 원문 보완 지점**을 확인한 결과다.

**검증 입력과 출처**

실행 검사는 run 크기 0·1·2·63·64·65·130·512, ASC/DESC/NULL 조합과 역순 도착, 같은 key/섞인 OID, 17-byte 공통 prefix, 미지원 suffix fallback, 64-word 경계, 거절 경계, record overflow를 포함한다. 구체적 실행 검사와 모든 유한 입력에 대한 증명은 별도 근거다.

원본: [radix.html](radix.html), SHA-256 `a5d2a8f743c0527f901365801b399c993b963f83a63e1ca0edb2a10419322e08`.

작업 위치: `/home/vimkim/learn/cubrid-dev2-btree-radix-sort-lean-verification`. 원본 HTML과 Lean 검증 결과를 함께 버전 관리하며, 재생성할 수 있는 `.lake/` build 출력은 제외한다. 추적 항목은 work-tracker **377**이다.
