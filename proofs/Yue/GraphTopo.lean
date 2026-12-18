import Yue.Graph

namespace Yue

section GraphTopo

theorem maxAB_le {a b B : Nat} (ha : a ≤ B) (hb : b ≤ B) : maxAB a b ≤ B := by
  unfold maxAB
  split <;> omega

/-- 输入取最大值（空列表为 0）。 -/
def inputMax (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | j :: js => maxAB (f j) (inputMax f js)

theorem le_inputMax (f : Nat → Nat) (j : Nat) (js : List Nat) (hj : j ∈ js) :
    f j ≤ inputMax f js := by
  induction js with
  | nil => cases hj
  | cons k ks ih =>
    simp only [List.mem_cons] at hj
    cases hj with
    | inl h =>
      rw [h, inputMax]
      exact le_maxAB_left (f k) (inputMax f ks)
    | inr h =>
      rw [inputMax]
      exact Nat.le_trans (ih h) (le_maxAB_right (f k) (inputMax f ks))

theorem inputMax_le (f : Nat → Nat) (js : List Nat) (B : Nat)
    (h : ∀ j ∈ js, f j ≤ B) : inputMax f js ≤ B := by
  induction js with
  | nil => simp [inputMax]
  | cons k ks ih =>
    rw [inputMax]
    apply maxAB_le
    · exact h k (by simp)
    · apply ih
      intro j hj
      exact h j (by simp [hj])

/-- 非空列表的函数最大值一定在某个元素上取得；空列表为 0。 -/
theorem inputMax_attained (f : Nat → Nat) (js : List Nat) :
    js = [] ∨ ∃ j ∈ js, inputMax f js = f j := by
  induction js with
  | nil => left; rfl
  | cons k ks ih =>
    right
    rw [inputMax]
    by_cases hlt : f k < inputMax f ks
    · simp only [maxAB, hlt, ↓reduceIte]
      cases ih with
      | inl hks =>
        rw [hks] at hlt
        simp [inputMax] at hlt
      | inr hex =>
        obtain ⟨j, hj, heq⟩ := hex
        exact ⟨j, by simp [hj], heq⟩
    · simp only [maxAB, hlt, ↓reduceIte]
      exact ⟨k, by simp, rfl⟩

/-- 合法有向无环输入表：节点下标范围为 `0..n-1`，输入也不越界。 -/
def ValidGraph (inputs : Nat → List Nat) (n : Nat) : Prop :=
  ∀ i, i < n → ∀ j, j ∈ inputs i → j < n

/-- 拓扑标号 DAG：每条输入边都指向更小的节点下标（DAG 经拓扑重标号后的形式）。 -/
def RankedGraph (inputs : Nat → List Nat) : Prop :=
  ∀ i j, j ∈ inputs i → j < i

theorem ranked_valid (inputs : Nat → List Nat) {n : Nat}
    (h : RankedGraph inputs) : ValidGraph inputs n := by
  intro i hi j hj
  have := h i j hj
  omega

theorem inputMax_congr (f g : Nat → Nat) (js : List Nat)
    (h : ∀ j ∈ js, f j = g j) : inputMax f js = inputMax g js := by
  induction js with
  | nil => rfl
  | cons k ks ih =>
    rw [inputMax, inputMax, h k (by simp)]
    have hrest : ∀ j ∈ ks, f j = g j := by
      intro j hj
      exact h j (by simp [hj])
    rw [ih hrest]

/-- 到达时刻的一步方程骨架：只对下标更小的输入使用递归结果。 -/
def arrivalStep (lat : Nat → Nat) (inputs : Nat → List Nat) (i : Nat)
    (rec : (j : Nat) → j < i → Nat) : Nat :=
  lat i + inputMax (fun j => if hj : j < i then rec j hj else 0) (inputs i)

/-- 节点到达时刻：自身延迟加到所有输入的到达时刻最大值上。 -/
def arrival (lat : Nat → Nat) (inputs : Nat → List Nat) : Nat → Nat :=
  WellFounded.fix Nat.lt_wfRel.wf (fun i rec => arrivalStep lat inputs i rec)

theorem arrival_eq (lat : Nat → Nat) (inputs : Nat → List Nat)
    (hrank : RankedGraph inputs) (i : Nat) :
    arrival lat inputs i =
      lat i + inputMax (arrival lat inputs) (inputs i) := by
  unfold arrival
  rw [WellFounded.fix_eq]
  unfold arrivalStep
  apply congrArg (fun x => lat i + x)
  apply inputMax_congr
  intro j hj
  have hjlt : j < i := hrank i j hj
  simp only [hjlt, ↓reduceDIte]

/-- 带权路径：从某源节点（输入为空）沿输入边到目标节点的延迟总和。 -/
inductive PathLat (inputs : Nat → List Nat) (lat : Nat → Nat) :
    Nat → Nat → Nat → Prop
  | source (i : Nat) (h : inputs i = []) : PathLat inputs lat i i (lat i)
  | step {j i k w : Nat} (h : j ∈ inputs i) (p : PathLat inputs lat k j w) :
      PathLat inputs lat k i (w + lat i)

/-- 任意路径权重都不超过目标节点的到达时刻。 -/
theorem pathLat_le_arrival (lat : Nat → Nat) (inputs : Nat → List Nat)
    (hrank : RankedGraph inputs) {k i w : Nat}
    (p : PathLat inputs lat k i w) : w ≤ arrival lat inputs i := by
  induction p with
  | source i h =>
    rw [arrival_eq lat inputs hrank i, h]
    simp [inputMax]
  | step h p ih =>
    rename_i j i k w
    have hle : arrival lat inputs j ≤
        inputMax (arrival lat inputs) (inputs i) := le_inputMax _ _ _ h
    rw [arrival_eq lat inputs hrank i]
    omega

/-- 到达时刻一定由某条源到该节点的路径取得（最长路径）。 -/
theorem arrival_attained (lat : Nat → Nat) (inputs : Nat → List Nat)
    (hrank : RankedGraph inputs) (i : Nat) :
    ∃ k w, PathLat inputs lat k i w ∧ w = arrival lat inputs i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hnil : inputs i = []
    · refine ⟨i, lat i, PathLat.source i hnil, ?_⟩
      rw [arrival_eq lat inputs hrank i, hnil]
      simp [inputMax]
    · cases hmax : inputMax_attained (arrival lat inputs) (inputs i) with
      | inl h => exact absurd h hnil
      | inr hex =>
        obtain ⟨j, hj, heq⟩ := hex
        have hjlt : j < i := hrank i j hj
        obtain ⟨k, w, p, hw⟩ := ih j hjlt
        refine ⟨k, w + lat i, PathLat.step hj p, ?_⟩
        rw [arrival_eq lat inputs hrank i, heq, hw]
        exact Nat.add_comm (arrival lat inputs j) (lat i)

/-- 并行输入补 `pad` 后恰好对齐到该节点的最大输入到达时刻。 -/
def padFor (arr : Nat → Nat) (inputs : List Nat) (j : Nat) : Nat :=
  inputMax arr inputs - arr j

theorem padFor_aligns (arr : Nat → Nat) (inputs : List Nat) (j : Nat)
    (hj : j ∈ inputs) :
    arr j + padFor arr inputs j = inputMax arr inputs := by
  have hle := le_inputMax arr j inputs hj
  unfold padFor
  omega

theorem padFor_le_max (arr : Nat → Nat) (inputs : List Nat) (j : Nat) :
    padFor arr inputs j ≤ inputMax arr inputs := by
  unfold padFor
  omega

/-- 拓扑序：包含 `0..n-1` 全部节点一次，且每条输入边都排在消费者之前。 -/
def TopoOrder (inputs : Nat → List Nat) (n : Nat) (order : List Nat) : Prop :=
  order.length = n ∧ order.Nodup ∧ (∀ i, i < n → i ∈ order) ∧
    ∀ i, i < n → ∀ j, j ∈ inputs i →
      j ∈ order ∧ List.idxOf j order < List.idxOf i order

theorem idxOf_range {j n : Nat} (h : j < n) :
    List.idxOf j (List.range n) = j := by
  have hmem : j ∈ List.range n := List.mem_range.mpr h
  have hlen : List.idxOf j (List.range n) < (List.range n).length :=
    List.idxOf_lt_length_of_mem hmem
  have h1 := List.getElem_idxOf (xs := List.range n) hlen
  have h2 := List.getElem_range (j := List.idxOf j (List.range n)) hlen
  rw [h2] at h1
  exact h1

/-- 任意拓扑标号 DAG 的 `List.range n` 就是合法拓扑序：存在性构造。 -/
theorem range_is_topo (inputs : Nat → List Nat) (n : Nat)
    (hrank : RankedGraph inputs) :
    TopoOrder inputs n (List.range n) := by
  refine ⟨by simp, List.nodup_range, ?_, ?_⟩
  · intro i hi
    exact List.mem_range.mpr hi
  · intro i hi j hj
    have hjlt : j < i := hrank i j hj
    refine ⟨List.mem_range.mpr (by omega), ?_⟩
    rw [idxOf_range (by omega), idxOf_range hi]
    exact hjlt

/-- 非平凡有向路径（至少一条边）。 -/
inductive ReachNontrivial (inputs : Nat → List Nat) : Nat → Nat → Prop
  | single {j i : Nat} (h : j ∈ inputs i) : ReachNontrivial inputs j i
  | step {k j i : Nat} (h : j ∈ inputs i) (r : ReachNontrivial inputs k j) :
      ReachNontrivial inputs k i

/-- 任何非平凡路径都严格增大下标（有向无环）。 -/
theorem ranked_reach_lt (inputs : Nat → List Nat) (hrank : RankedGraph inputs)
    {k i : Nat} (hr : ReachNontrivial inputs k i) : k < i := by
  induction hr with
  | single h => exact hrank _ _ h
  | step h r ih =>
    rename_i j i
    have hj : j < i := hrank i j h
    have h1 : k < j := ih
    omega

/-- 拓扑标号图不存在非平凡环。 -/
theorem ranked_no_cycle (inputs : Nat → List Nat) (hrank : RankedGraph inputs)
    (i : Nat) : ¬ ReachNontrivial inputs i i := by
  intro hr
  have := ranked_reach_lt inputs hrank hr
  omega

/-- 任何带合法拓扑序的图都不存在非平凡环（有环必被拓扑序检查拒绝）。 -/
theorem topo_reach_lt (inputs : Nat → List Nat) (n : Nat) (order : List Nat)
    (hvalid : ValidGraph inputs n) (htopo : TopoOrder inputs n order)
    {k i : Nat} (_hk : k < n) (hi : i < n) (hr : ReachNontrivial inputs k i) :
    List.idxOf k order < List.idxOf i order := by
  induction hr with
  | single h => exact (htopo.2.2.2 _ hi _ h).2
  | step h r ih =>
    rename_i j i'
    have hj : j < n := hvalid i' hi j h
    have h1 : List.idxOf k order < List.idxOf j order := ih hj
    have h2 := (htopo.2.2.2 i' hi j h).2
    omega

theorem topo_no_cycle (inputs : Nat → List Nat) (n : Nat) (order : List Nat)
    (hvalid : ValidGraph inputs n) (htopo : TopoOrder inputs n order)
    (i : Nat) (hi : i < n) : ¬ ReachNontrivial inputs i i := by
  intro hr
  have := topo_reach_lt inputs n order hvalid htopo hi hi hr
  omega

/-- 判断下标 `i` 是否汇点（没有任何节点把它作为输入）。 -/
def isSink (inputs : Nat → List Nat) (n i : Nat) : Bool :=
  (List.range n).all (fun k => decide (i ∉ inputs k))

/-- 全部汇点列表（保持下标升序）。 -/
def sinkList (inputs : Nat → List Nat) (n : Nat) : List Nat :=
  (List.range n).filter (isSink inputs n)

theorem mem_sinkList (inputs : Nat → List Nat) (n i : Nat) :
    i ∈ sinkList inputs n ↔ i < n ∧ ∀ k, k < n → i ∉ inputs k := by
  unfold sinkList isSink
  rw [List.mem_filter]
  constructor
  · intro h
    obtain ⟨hm, hb⟩ := h
    rw [List.mem_range] at hm
    refine ⟨hm, ?_⟩
    rw [List.all_eq_true] at hb
    intro k hk hmem
    have hdec := hb k (List.mem_range.mpr hk)
    exact (of_decide_eq_true hdec) hmem
  · intro h
    refine ⟨List.mem_range.mpr h.1, ?_⟩
    rw [List.all_eq_true]
    intro k hk
    have hklt := List.mem_range.mp hk
    exact decide_eq_true (h.2 k hklt)

/-- 非空列表的最大值一定由某个元素取得。 -/
theorem maxList_attained (xs : List Nat) :
    xs = [] ∨ ∃ x, x ∈ xs ∧ maxList xs = x := by
  induction xs with
  | nil => left; rfl
  | cons y ys ih =>
    right
    rw [maxList]
    unfold maxAB
    split
    · rename_i hlt
      cases ih with
      | inl hys => rw [hys] at hlt; simp [maxList] at hlt
      | inr hex =>
        obtain ⟨x, hx, heq⟩ := hex
        exact ⟨x, by simp [hx], heq⟩
    · exact ⟨y, by simp, rfl⟩

/-- 全图总延迟：所有汇点到达时刻的最大值。 -/
def totalLatency (inputs : Nat → List Nat) (arr : Nat → Nat) (n : Nat) : Nat :=
  maxList ((sinkList inputs n).map arr)

theorem sink_le_totalLatency (inputs : Nat → List Nat) (arr : Nat → Nat) (n i : Nat)
    (hi : i ∈ sinkList inputs n) :
    arr i ≤ totalLatency inputs arr n := by
  unfold totalLatency
  exact le_maxList (arr i) _ (List.mem_map.mpr ⟨i, hi, rfl⟩)

theorem totalLatency_attained (inputs : Nat → List Nat) (arr : Nat → Nat) (n : Nat)
    (hne : sinkList inputs n ≠ []) :
    ∃ i ∈ sinkList inputs n, totalLatency inputs arr n = arr i := by
  unfold totalLatency
  have hm : (sinkList inputs n).map arr ≠ [] := by
    cases hs : sinkList inputs n with
    | nil => exact absurd hs hne
    | cons x xs => simp
  cases maxList_attained ((sinkList inputs n).map arr) with
  | inl hempty => exact absurd hempty hm
  | inr hex =>
    obtain ⟨v, hv, heq⟩ := hex
    rw [List.mem_map] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    exact ⟨i, hi, heq⟩

/-- 拓扑标号图的最大下标节点必为汇点，因此汇点集合非空。 -/
theorem ranked_highest_is_sink (inputs : Nat → List Nat) (hrank : RankedGraph inputs)
    {n : Nat} (hn : 0 < n) : n - 1 ∈ sinkList inputs n := by
  rw [mem_sinkList]
  refine ⟨by omega, ?_⟩
  intro k hk hmem
  have := hrank k (n - 1) hmem
  omega

/-- 总延迟确实由某个汇点取得。 -/
theorem ranked_totalLatency_attained (inputs : Nat → List Nat) (arr : Nat → Nat)
    (hrank : RankedGraph inputs) {n : Nat} (hn : 0 < n) :
    ∃ i ∈ sinkList inputs n, totalLatency inputs arr n = arr i := by
  apply totalLatency_attained
  intro h
  have hmem := ranked_highest_is_sink inputs hrank hn
  rw [h] at hmem
  cases hmem

end GraphTopo

end Yue
