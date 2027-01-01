/- Independent narrow actual low system and finite positive threshold,
extracted from the genuine degree-neutral checkpoint geometry without
the unavailable retained-segment proof stack. -/
module
public import GeneralMultibrot.PrimitiveActualLowSystem
public import GeneralMultibrot.PrimitiveActualLowCoverLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveActualLowCoverLift
namespace GeneralMultibrot.ActualPrimitivePseudoNarrowLowSystem
set_option maxHeartbeats 2500000
/-- Actual low collars below *arbitrary* prescribed positive heights,
with verified global compact-core and covering/periodic properties. -/
theorem actual_low_system_below {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    (D:PhysicalHoles U K){P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)
    (E:EndExhaustion (U:=U) (K:=K) P h)
    (b:Option (Fin p)→ℝ)(hb:∀i,0<b i):
    ∃L:LowSystem H,∀i,L.k i<b i:=by
  choose k hk hkhalf hkl using fun e=>exists_low_lift (H.af e) D.openDomain
  let k':Option (Fin p)→ℝ:=fun i=>min (k i) (b i)/2
  have hk' i:0<k' i:=half_pos (lt_min (hk i) (hb i))
  have hk'k i:k' i≤k i:=(half_lt_self (lt_min (hk i) (hb i))).le.trans (min_le_left _ _)
  have hk'h i:k' i≤h i/2:=(hk'k i).trans (hkhalf i)
  refine ⟨⟨k',hk',hk'h,fun i=>(hkl i (k' i) (hk' i) (hk'k i)).1,
    fun i=>(hkl i (k' i) (hk' i) (hk'k i)).2,
    actual_compact_individual D H E k' hk' (fun i=>(hk'h i).trans (half_le_self (H.pos i).le))⟩,?_⟩
  exact fun i=>(half_lt_self (lt_min (hk i) (hb i))).trans_le (min_le_right _ _)

/-- A common physical thin choice avoiding all genuine middle bands.
No uniform cutoff across unrelated maps is needed; all finite
families and the same actual canonical system are retained. -/
theorem actual_thin_ends_avoid_all_middle {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    (D:PhysicalHoles U K){P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)
    (E:EndExhaustion (U:=U) (K:=K) P h)
    (δ:Option (Fin p)→ℝ)(hδ:∀i,0<δ i∧δ i<h i/2):
    ∃ L:LowSystem H,(∀i,L.k i<δ i)∧
      ∀i j z w,z∈S (h i)→w∈S (L.k j)→P i z=P j w→
        z.im<δ i∨h i-δ i<z.im:=by
  let T:Option (Fin p)→Set ℂ:=fun i=>Icc (0:ℝ) 1 ×ℂ Icc (δ i) (h i-δ i)
  have hTS(i:Option (Fin p)):T i⊆S (h i):=fun z hz=>⟨(hδ i).1.trans_le hz.2.1,
    hz.2.2.trans_lt (sub_lt_self _ (hδ i).1)⟩
  let C:=⋃i,P i '' T i
  have hCc:IsCompact C:=isCompact_iUnion fun i=>
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn ((H.af i).diff.continuousOn.mono (hTS i))
  have hCY:C⊆physicalDomain U K:=by
    intro z hz
    obtain ⟨i,w,hw,rfl⟩:=mem_iUnion.1 hz
    exact (H.af i).maps (hTS i hw)
  have hAvoid(i:Option (Fin p)):Cᶜ∈physicalF U K i:=by
    cases i with
    | none=>exact ⟨C,fun z hz=>(hCY hz).1,hCc,subset_rfl⟩
    | some j=>
      apply hCc.isClosed.isOpen_compl.mem_nhdsSet.mpr
      intro z hz hc
      exact (hCY hc).2 (mem_iUnion.2 ⟨j,hz⟩)
  choose e he heLow using fun i=>(H.af i).low Cᶜ (hAvoid i)
  obtain ⟨L,hL⟩:=actual_low_system_below D H E (fun i=>min (δ i) (e i))
    (fun i=>lt_min (hδ i).1 (he i))
  refine ⟨L,fun i=>(hL i).trans_le (min_le_left _ _),?_⟩
  intro i j z w hz hw heq
  have hwC:P j w∉C:=heLow j w (S_mono ((L.half j).trans (half_le_self (H.pos j).le)) hw)
    (hw.2.trans ((hL j).trans_le (min_le_right _ _)))
  by_contra! hn
  let n:ℤ:=-⌊z.re⌋
  let v:=z+(n:ℂ)
  have hvT:v∈T i:=by
    change v.re∈Icc (0:ℝ) 1∧v.im∈Icc (δ i) (h i-δ i)
    have hvr:v.re=z.re-(⌊z.re⌋:ℝ):=by simp [v,n,sub_eq_add_neg]
    have hvi:v.im=z.im:=by simp [v]
    rw [hvr,hvi]
    exact ⟨⟨sub_nonneg.2 (Int.floor_le _),(Int.fract_lt_one _).le⟩,hn⟩
  have hvP:P i v=P i z:=(H.af i).per hz n
  exact hwC (heq ▸ hvP ▸ mem_iUnion.2 ⟨i,v,hvT,rfl⟩)


/-- A finite collection of positive physical heights has a common
positive lower threshold, even if the collection is empty. -/
theorem actual_common_positive_height {α:Type}[Fintype α](u:α→ℝ)(hu:∀i,0<u i):∃δ>0,∀i,δ≤u i:=by
  classical
  have hf(S:Finset α):∃δ>0,∀i∈S,δ≤u i:=by
    induction S using Finset.induction_on with
    |empty=>exact ⟨1,one_pos,by simp⟩
    |insert x S hx ih=>
      obtain ⟨δ,hδ,hD⟩:=ih
      refine ⟨min δ (u x),lt_min hδ (hu x),fun i hi=>?_⟩
      rcases Finset.mem_insert.1 hi with rfl|hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hD i hi)
  obtain ⟨δ,hδ,hU⟩:=hf Finset.univ
  exact ⟨δ,hδ,fun i=>hU i (Finset.mem_univ _)⟩

end GeneralMultibrot.ActualPrimitivePseudoNarrowLowSystem
