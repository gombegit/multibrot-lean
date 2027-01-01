/- Topological heart of KL Prop. 2.12 (orientation-matched overlaps):
a genuine physical path sharing the outer island and avoiding actual
rectangle side arcs is trapped from a matching roof back to the open
base, and from the base to its first matching roof. No equal-height
premise on the other path. -/
module
public import GeneralMultibrot.RouteOrderVerified
public import GeneralMultibrot.ActualFiniteIslandWalk

@[expose] public section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualFiniteIslandWalk
namespace GeneralMultibrot.ActualBigTrappedPaths
set_option maxHeartbeats 7000000

variable {X Isl:Type} [TopologicalSpace X] [T2Space X] {A:Arch X Isl}
variable {k:ℕ} {R:Isl} {I:ℕ→Isl} {bas:Set X} {rof:ℕ→Set X}
variable {a b:ℕ→unitInterval→X} {Φ:ℕ→unitInterval×unitInterval→X}

/-- The chart-level Big structure restricts exactly to an earlier
actual first-hit column, retaining every physical side. -/
theorem big_restrict (B:Big A k R I bas rof a b Φ) {j:ℕ} (hj:j≤k):Big A j R I bas rof a b Φ:=
  ⟨fun i hi hij=>B.rct i hi (hij.trans hj),B.bas_sub,fun i hi hij=>B.rof_sub i hi (hij.trans hj),
    fun i hi hij=>B.ne i hi (hij.trans hj),fun i l hi hil hlj=>B.inj i l hi hil (hlj.trans hj)⟩

variable {v:ℕ→Option Isl} {m:ℕ} {γ:ℝ→X} {c d:ℕ→ℝ}

/-- True backward capture from a matching roof; the full walk can
have any number of distinct islands. No assumed height equality. -/
theorem actual_big_backward_capture (B:Big A k R I bas rof a b Φ) (hk:1≤k)
    (w:Wk A v m γ c d) (hR:v 0=some R)
    (hEnd:γ (d (m-1))∈rof k)
    (hNoEnd:∀n<m,v n≠some (I k))
    (hSide:∀t∈Icc (c 0) (d (m-1)),γ t∉sid (a k) (b k)):
    γ (c 0)∈bas ∧ MapsTo γ (Ioo (c 0) (d (m-1))) (Op (Φ k)) ∧
      MapsTo γ (Icc (c 0) (d (m-1))) (Hf (Φ k)):=by
  let P:=B.rct k hk le_rfl
  have hEndI:γ (d (m-1))∈A.isle (I k):=B.rof_sub k hk le_rfl hEnd
  have hNear:∀ᶠ t in 𝓝[<] (d (m-1)),γ t∈Op (Φ k):=by
    have h:=P.enter (γ:=γ) (D:=Iio (d (m-1))) w.tendsto_last (P.rof_hf hEnd)
      (w.left_last.mono fun t ht=>A.free_S (w.mem_W t (Ioo_subset_Icc_self (w.last_sub ht))) (w.free_last ht))
    filter_upwards [h,w.left_last] with t ht ht'
    rcases P.hf_cases ht with hB|hQ|hO
    · exact False.elim (w.free_last ht' R (B.bas_sub hB))
    · exact False.elim (w.free_last ht' (I k) (B.rof_sub k hk le_rfl hQ))
    · exact hO
  have hInside:MapsTo γ (Ioo (c 0) (d (m-1))) (Op (Φ k)):=by
    intro t ht
    apply P.stay (w.conn isPreconnected_Ioo Ioo_subset_Icc_self) ?_ ?_ ⟨t,ht,rfl⟩
    · rintro _ ⟨y,hy,rfl⟩
      refine ⟨hSide y (Ioo_subset_Icc_self hy),?_,?_⟩
      · exact fun hB=>w.noret y hy R (B.bas_sub hB) hR
      · exact fun hB=>w.not_last hNoEnd (Ioo_subset_Ico_self hy) (B.rof_sub k hk le_rfl hB)
    · obtain ⟨y,hy,hy'⟩:=((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT w.c0_lt)).and hNear).exists
      exact ⟨γ y,⟨y,hy,rfl⟩,hy'⟩
  have hStartRange:γ (c 0)∈range (Φ k):=P.closed.mem_of_tendsto (w.tendsto_right ⟨le_rfl,w.c0_lt⟩)
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT w.c0_lt)).mono fun t ht=>Rct.hf_range (Rct.op_hf (hInside ht)))
  obtain ⟨J,hJ,hMem⟩:=w.mem_c 0 w.pos
  have hEq:J=R:=Option.some.inj (hJ.symm.trans hR)
  subst J
  have hStart:γ (c 0)∈bas:=by
    rcases P.mem_cases hStartRange with hs|hF
    · exact False.elim (hSide _ ⟨le_rfl,w.c0_lt.le⟩ hs)
    · rcases P.hf_cases hF with hs|hs|hs
      · exact hs
      · exact False.elim (B.ne k hk le_rfl (A.disj _ _ _ (B.rof_sub k hk le_rfl hs) hMem))
      · obtain ⟨i,hi,hik,he⟩:=A.op_isle P hs hMem
        exact False.elim (B.ne i hi hik.le he.symm)
  refine ⟨hStart,hInside,?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with ht0|ht0
  · rw [←ht0];exact P.bas_hf hStart
  rcases ht.2.lt_or_eq with ht1|ht1
  · exact Rct.op_hf (hInside ⟨ht0,ht1⟩)
  · rw [ht1];exact P.rof_hf hEnd

/-- True forward capture, up to an arbitrary first-contact time τ,
from the shared outer base. No return to outer island and no visit
to this roof island before τ. -/
theorem actual_big_forward_capture (B:Big A k R I bas rof a b Φ) (hk:1≤k)
    (w:Wk A v m γ c d) (hR:v 0=some R) (hStart:γ (c 0)∈bas)
    (hSide:∀t∈Icc (c 0) (d (m-1)),γ t∉sid (a k) (b k))
    {τ:ℝ} (hτ:τ∈Ioc (c 0) (d (m-1)))
    (hBefore:∀t∈Ioo (c 0) τ,γ t∉A.isle (I k)):
    MapsTo γ (Ioo (c 0) τ) (Op (Φ k))∧γ τ∈Hf (Φ k):=by
  let P:=B.rct k hk le_rfl
  have hStartI:γ (c 0)∈A.isle R:=B.bas_sub hStart
  have hRfree:∀t∈Ioo (c 0) (d (m-1)),γ t∉A.isle R:=fun t ht h=>w.noret t ht R h hR
  have hAfter:=w.after ⟨le_rfl,w.c0_lt⟩ hStartI hRfree
  have hEn:=P.enter (γ:=γ) (D:=Ioi (c 0)) (w.tendsto_right ⟨le_rfl,w.c0_lt⟩) (P.bas_hf hStart)
    (hAfter.mono fun t ht=>A.free_S (w.mem_W t (Ioo_subset_Icc_self ht.1)) ht.2)
  have hNear:∀ᶠ t in 𝓝[>] (c 0),γ t∈Op (Φ k):=by
    filter_upwards [hEn,hAfter] with t ht ht'
    rcases P.hf_cases ht with hB|hQ|hO
    · exact False.elim (ht'.2 R (B.bas_sub hB))
    · exact False.elim (ht'.2 (I k) (B.rof_sub k hk le_rfl hQ))
    · exact hO
  have hInside:MapsTo γ (Ioo (c 0) τ) (Op (Φ k)):=by
    intro t ht
    have hSub:Ioo (c 0) τ⊆Ioo (c 0) (d (m-1)):=fun y hy=>⟨hy.1,hy.2.trans_le hτ.2⟩
    apply P.stay (w.conn isPreconnected_Ioo (hSub.trans Ioo_subset_Icc_self)) ?_ ?_ ⟨t,ht,rfl⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨hSide y (Ioo_subset_Icc_self (hSub hy)),fun hb=>hRfree y (hSub hy) (B.bas_sub hb),fun hq=>hBefore y hy (B.rof_sub k hk le_rfl hq)⟩
    · obtain ⟨y,hy,hy'⟩:=((Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT hτ.1)).and hNear).exists
      exact ⟨γ y,⟨y,hy,rfl⟩,hy'⟩
  have hCont:Tendsto γ (𝓝[<] τ) (𝓝 (γ τ)):=by
    have H:ContinuousWithinAt γ (Ioo (c 0) τ) τ:=(w.cont τ ⟨hτ.1.le,hτ.2⟩).mono (fun y hy=>⟨hy.1.le,hy.2.le.trans hτ.2⟩)
    rwa [ContinuousWithinAt,nhdsWithin_Ioo_eq_nhdsLT hτ.1] at H
  have hRange:γ τ∈range (Φ k):=P.closed.mem_of_tendsto hCont
    ((Filter.eventually_mem_set.2 (Ioo_mem_nhdsLT hτ.1)).mono fun y hy=>Rct.hf_range (Rct.op_hf (hInside hy)))
  refine ⟨hInside,?_⟩
  rcases P.mem_cases hRange with hs|hf
  · exact False.elim (hSide τ ⟨hτ.1.le,hτ.2⟩ hs)
  · exact hf

/-- The first true point of the roof island on an entering path is
on the open roof itself, never on a side or in another filled island. -/
theorem actual_big_first_contact_on_roof (B:Big A k R I bas rof a b Φ) (hk:1≤k)
    (w:Wk A v m γ c d) (hR:v 0=some R) (hStart:γ (c 0)∈bas)
    (hSide:∀t∈Icc (c 0) (d (m-1)),γ t∉sid (a k) (b k))
    {τ:ℝ} (hτ:τ∈Ioc (c 0) (d (m-1)))
    (hBefore:∀t∈Ioo (c 0) τ,γ t∉A.isle (I k)) (hAt:γ τ∈A.isle (I k)):
    γ τ∈rof k:=by
  let P:=B.rct k hk le_rfl
  obtain ⟨_,hf⟩:=actual_big_forward_capture B hk w hR hStart hSide hτ hBefore
  rcases P.hf_cases hf with hb|hr|ho
  · exact False.elim (B.ne k hk le_rfl (A.disj _ _ _ hAt (B.bas_sub hb)))
  · exact hr
  · obtain ⟨i,hi,hik,he⟩:=A.op_isle P ho hAt
    exact False.elim (B.inj i k hi hik le_rfl he.symm)

/-- If the actual path ends at a later marked island, it cannot
avoid an earlier column's roof island: actual forward capture would
call the later island an earlier filled island. -/
theorem actual_big_earlier_island_must_be_visited (B:Big A k R I bas rof a b Φ) (hk:1≤k)
    (w:Wk A v m γ c d) (hR:v 0=some R) (hStart:γ (c 0)∈bas)
    (hSide:∀j,1≤j→j≤k→∀t∈Icc (c 0) (d (m-1)),γ t∉sid (a j) (b j))
    (hEnd:γ (d (m-1))∈A.isle (I k)) {j:ℕ} (hj:1≤j) (hjk:j<k):
    ∃t∈Ioo (c 0) (d (m-1)),γ t∈A.isle (I j):=by
  by_contra! hNo
  have B':=big_restrict B hjk.le
  let P:=B.rct j hj hjk.le
  obtain ⟨_,hf⟩:=actual_big_forward_capture B' hj w hR hStart (hSide j hj hjk.le)
    (show d (m-1)∈Ioc (c 0) (d (m-1)) from ⟨w.c0_lt,le_rfl⟩) hNo
  rcases P.hf_cases hf with hb|hr|ho
  · exact B.ne k hk le_rfl (A.disj _ _ _ hEnd (B.bas_sub hb))
  · exact B.inj j k hj hjk le_rfl (A.disj _ _ _ (B.rof_sub j hj hjk.le hr) hEnd)
  · obtain ⟨i,hi,hij,he⟩:=A.op_isle P ho hEnd
    exact B.inj i k hi (hij.trans hjk) le_rfl he.symm

end GeneralMultibrot.ActualBigTrappedPaths
