/-
Private general-degree Multibrot AL4.3. Finite nontrivial contact
gaps of a true complete path in a sewn filled surface. Every
sufficiently short gap lies at one actual compact island, has
a genuine completed ordinary strip lift and cannot reach its
upper ideal boundary. The actual cap-local physical paired
ray transport proves the same exact marked side at both ends.
This is local on the true cap; no global injectivity of the
sewn projection is asserted.
-/
module
public import GeneralMultibrot.CanonicalActualSewnSmallGapEndpoint
public import GeneralMultibrot.CanonicalActualFiniteGapClosure
public import GeneralMultibrot.CanonicalLandedArcMark
public import GeneralMultibrot.CanonicalActualGapPhase

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalActualSewnSmallGapEndpoint
noncomputable section
namespace GeneralMultibrot.CanonicalActualSewnFiniteGaps
set_option maxHeartbeats 2400000

/-- Genuine ordinary phase at the initial endpoint of any actual
completed physical gap. One first takes its first half, which
lands only at the initial endpoint, and then reparameterizes
the positive-time approach back to the original path. -/
theorem actual_completed_gap_initial_ordinary {K:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K)(R:ReflectedOrdinaryEnd θ P h)
    {p q:ℂ}(γ:Path p q)(hp:p∈K)(hγ:∀t∈Ioo (0:I) 1,γ t∈Kᶜ):
    ∃x:ℝ,Tendsto (θ∘γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x)):=by
  obtain ⟨w,hw,hl⟩:=actual_completed_gap_start_phase E hK γ hp hγ
  obtain ⟨x,hx⟩:=R.axisPhase_onto_sphere hw
  exact ⟨x,by rw [hx];exact hl⟩

/-- The final ordinary phase follows from the genuine reversed
completed initial path, keeping the original parameter. -/
theorem actual_completed_gap_final_ordinary {K:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K)(R:ReflectedOrdinaryEnd θ P h)
    {p q:ℂ}(γ:Path p q)(hq:q∈K)(hγ:∀t∈Ioo (0:I) 1,γ t∈Kᶜ):
    ∃y:ℝ,Tendsto (θ∘γ.extend) (𝓝[<] (1:ℝ)) (𝓝 (R.axisPhase y)):=by
  obtain ⟨w,hw,hl⟩:=actual_completed_gap_finish_phase E hK γ hq hγ
  obtain ⟨x,hx⟩:=R.axisPhase_onto_sphere hw
  exact ⟨x,by rw [hx];exact hl⟩

/-- The actual physical target island/cap/ray data associated
to one actual sewn source island and chosen ordinary system.
All data are genuine analytic/geometric objects. The sole
source-side interval list is transported by the same exact
degree-one ordinary boundary coordinate T.k. -/
structure SewnPairedIsland {d:ℕ}(hd:2≤d)(c:ℂ)(K':Set ℂ)(Q:ℂ→ℂ)(k:ℝ)(m:ℕ)(r':ℕ→ℝ) where
  K : Set ℂ
  Y : Set ℂ
  φ : ℂ→ℂ
  θ : ℂ→ℂ
  P : ℂ→ℂ
  J : ℂ→ℂ
  h : ℝ
  E : ExteriorPair K φ θ
  Kcompact : IsCompact K
  Kfilled : K⊆filledJuliaSet d c
  Youtside : Y⊆Kᶜ
  A : UniversalEnd Y (𝓝ˢ K) θ P h
  R : ReflectedOrdinaryEnd θ P h
  T : EndTransport Q P J k h
  H : ℂ≃ₜℂ
  K_eq : K'=H '' K
  O : Set ℂ
  Oopen : IsOpen O
  KO : K'⊆O
  Jcap : ∀z∈O,J z=H.symm z
  C : Set ℂ
  Cfinite : C.Finite
  pairs : ActualPairedCutSystem hd c K θ C
  r : ℕ→ℝ
  cover : ∀x:ℝ,R.axisPhase x∈C↔∃i:Fin m,∃n:ℤ,x=r i+n
  side : ∀x:ℝ,R.axisPhase x∉C→∃i:Fin m,∃n:ℤ,x∈Ioo (r i+n) (r (i+1)+n)
  next : ∀i:Fin m,∀n:ℤ,R.axisPhase (r (i+1)+n)∈C
  marks : ∀j:ℕ,T.k (r' j)=r j

/-- Finite actual sewn small-gap theorem for each path contact
compact set missing the finitely many true transferred cusp
vertices. The exact local radius is derived, not postulated. -/
theorem SewnPairedIsland.actual_local_gap_same_side {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {K':Set ℂ}{Q:ℂ→ℂ}{k:ℝ}{m:ℕ}{r':ℕ→ℝ}
    (B:SewnPairedIsland hd c K' Q k m r')
    {U:Set ℂ}(hU:IsCompact U)(hUK:U⊆K')
    (hNo:∀j:Fin B.pairs.m,B.H (B.pairs.pair j).p∉U):
    ∃δ>0,∀p q:ℂ,p∈U→q∈U→∀(γ:Path p q),∀{J J':Set ℝ}(β:ProperIdealPath k 0 0 J J'),
      (∀t∈Ioo (0:I) 1,Q (β.path t)=γ t)→
      (∀t∈Ioo (0:I) 1,γ t∈ball p δ)→
      ∃i:Fin m,∃n:ℤ,(β.path 0).re∈Ioo (r' i+n) (r' (i+1)+n)∧
        (β.path 1).re∈Ioo (r' i+n) (r' (i+1)+n):=by
  have hNo':∀j:Fin B.pairs.m,(B.pairs.pair j).p∉B.H.symm '' U:=by
    intro j hj
    obtain ⟨z,hz,hzEq⟩:=hj
    apply hNo j
    have ee:=congrArg B.H hzEq
    rw [B.H.apply_symm_apply] at ee
    exact ee ▸ hz
  exact actual_completed_sewn_small_gap_same_side hd hc B.E B.Kcompact B.Kfilled B.Youtside B.A B.R
    B.T B.H B.K_eq B.Oopen hU hUK (hUK.trans B.KO) B.Jcap B.Cfinite B.pairs hNo'
    B.r r' B.cover B.side B.next B.marks

/-- Complete physical ordinary class for an actual finished
source gap joining two compact holes. It is either lower-lower
or reaches the true upper line. This is derived from actual
ordinary phase limits and the actual universal cover lift. -/
theorem actual_completed_source_gap_class {ι:Type*}{Y:Set ℂ}
    {K:ι→Set ℂ}{φ θ P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y (fun i=>𝓝ˢ (K i)) P h)(hY:IsOpen Y)
    (E:∀i,ExteriorPair (K i) (φ i) (θ i))(hK:∀i,IsCompact (K i))
    (hYK:∀i,Y⊆(K i)ᶜ)(R:∀i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    {p q:ℂ}(γ:Path p q){i j:ι}(hp:p∈K i)(hq:q∈K j)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈Y):
    ∃e:ℝ,∃β:ProperIdealPath (h i) 0 e univ univ,
      (e=0∨e=h i)∧∀t∈Ioo (0:I) 1,P i (β.path t)=γ t:=by
  obtain ⟨x,hx⟩:=actual_completed_gap_initial_ordinary (E i) (hK i) (R i) γ hp (fun t ht=>hYK i (hγ t ht))
  obtain ⟨y,hy⟩:=actual_completed_gap_final_ordinary (E j) (hK j) (R j) γ hq (fun t ht=>hYK j (hγ t ht))
  have hm:MapsTo γ.extend (Ioo (0:ℝ) 1) Y:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hγ _ ht
  obtain ⟨T,T',L,e,β,h0,hProj,hClass⟩:=actual_fine_gap_marked_class H hY E hYK R x y γ.continuous_extend.continuousOn hm hx hy
  exact ⟨e,β,hClass.elim (fun h=>Or.inl h.2.1) (fun h=>Or.inr h.1),
    fun t ht=>by rw [hProj t ht,Path.extend_apply _ t.2]⟩

/-- Every true complete sewn path avoiding the finite cusp
vertices has FINITELY MANY genuinely nontrivial marked
contact gaps. The source-side same-interval criterion is
proved in the sewn chart itself, via actual local transport
of the physical paired rays. -/
theorem actual_finite_sewn_nontrivial_gaps {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {m:ℕ}(K:Fin m→Set ℂ){Y Cusp:Set ℂ}
    {φ θ P:Fin m→ℂ→ℂ}{h:Fin m→ℝ}
    (H:Sys Y (fun i=>𝓝ˢ (K i)) P h)(hY:IsOpen Y)
    (E:∀i,ExteriorPair (K i) (φ i) (θ i))(hK:∀i,IsCompact (K i))
    (hMeet:∀{i j:Fin m},i≠j→K i∩K j⊆Cusp)(hYK:∀i,Y⊆(K i)ᶜ)
    (A:∀i,UniversalEnd Y (𝓝ˢ (K i)) (θ i) (P i) (h i))
    (R:∀i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    (b:Fin m→ℕ)(r:Fin m→ℕ→ℝ)
    (B:∀i,SewnPairedIsland hd c (K i) (P i) (h i) (b i) (r i))
    (hCusp:∀i,∀j:Fin (B i).pairs.m,(B i).H ((B i).pairs.pair j).p∈Cusp)
    (γ:C(I,ℂ))(hNo:∀t,γ t∉Cusp)(hγ:∀t:I,γ t∉⋃i,K i→γ t∈Y):
    {st:I×I|st∈actualContactGaps (γ⁻¹' (⋃i,K i))∧
      ¬∃ i:Fin m,∃ β:ProperIdealPath (h i) 0 0 univ univ,
        γ st.1∈K i∧γ st.2∈K i∧
        (∀t∈Ioo (0:I) 1,P i (β.path t)=γ (Icc.convexComb st.1 st.2 t))∧
        ∃j:Fin (b i),∃n:ℤ,(β.path 0).re∈Ioo (r i j+n) (r i (j+1)+n)∧
          (β.path 1).re∈Ioo (r i j+n) (r i (j+1)+n)}.Finite:=by
  classical
  let Bad:={st:I×I|st∈actualContactGaps (γ⁻¹' (⋃i,K i))∧
      ¬∃ i:Fin m,∃ β:ProperIdealPath (h i) 0 0 univ univ,
        γ st.1∈K i∧γ st.2∈K i∧
        (∀t∈Ioo (0:I) 1,P i (β.path t)=γ (Icc.convexComb st.1 st.2 t))∧
        ∃j:Fin (b i),∃n:ℤ,(β.path 0).re∈Ioo (r i j+n) (r i (j+1)+n)∧
          (β.path 1).re∈Ioo (r i j+n) (r i (j+1)+n)}
  let U i:=K i∩range γ
  have hU(i:Fin m):IsCompact (U i):=(hK i).inter_right (isCompact_range γ.continuous).isClosed
  have hUN(i:Fin m)(j:Fin (B i).pairs.m):(B i).H ((B i).pairs.pair j).p∉U i:=by
    rintro ⟨_,t,ht⟩
    exact hNo t (ht.symm ▸ hCusp i j)
  choose δ hδ hδSide using fun i=>(B i).actual_local_gap_same_side hc (hU i)
    (show U i⊆K i from inter_subset_left) (hUN i)
  choose η hη hηFar using fun i=>actual_small_lift_not_far (E i) (hK i) (hYK i) (A i) (R i)
  obtain ⟨sig,hsig,hShort⟩:=actual_short_gap_single_petal K hK hMeet γ hNo
  by_cases hm:(Finset.univ:Finset (Fin m)).Nonempty
  · obtain ⟨i₀,_,hmin⟩:=Finset.exists_min_image Finset.univ (fun i:Fin m=>min (δ i) (η i)) hm
    let ε:=min (δ i₀) (η i₀)
    have hε:0<ε:=lt_min (hδ i₀) (hη i₀)
    obtain ⟨τ,hτ,hUC⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous γ.continuous) ε hε
    change Bad.Finite
    apply actual_finite_nontrivial_contact_gaps (Essential:=Bad) (fun st ht=>ht.1) (lt_min hsig hτ)
    intro st hst hLen hBad
    obtain ⟨i,hi,hj⟩:=hShort st hst (hLen.trans_le (min_le_left _ _))
    let ζ:=actualContactSubpath γ st
    have hst':st.1<st.2:=hst.2.2.1
    have hζ(t:I)(ht:t∈Ioo (0:I) 1):ζ t∈Y:=
      hγ _ (hst.2.2.2 _ (actual_contact_affine_mem_open hst' ht))
    obtain ⟨e,β,he,hProj⟩:=actual_completed_source_gap_class H hY E hK hYK R ζ hi hj hζ
    have hβ (t:I)(ht:t∈Ioo (0:I) 1):dist (P i (β.path t)) (γ st.1)<ε:=by
      rw [hProj t ht]
      change dist (γ (Icc.convexComb st.1 st.2 t)) (γ st.1)<ε
      apply hUC
      have hh₁:Icc.convexComb st.1 st.2 t≥st.1:=Icc.le_convexComb hst'.le t
      have hh₂:Icc.convexComb st.1 st.2 t≤st.2:=Icc.convexComb_le hst'.le t
      change dist ((Icc.convexComb st.1 st.2 t:I):ℝ) (st.1:ℝ)<τ
      have hh₁r : (st.1:ℝ)≤ ((Icc.convexComb st.1 st.2 t:I):ℝ) := hh₁
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hh₁r)]
      linarith [hLen.trans_le (min_le_right sig τ),show ((Icc.convexComb st.1 st.2 t:I):ℝ)≤(st.2:ℝ) from hh₂]

    have hSmallδ:ε≤δ i:=(hmin _ (Finset.mem_univ i)).trans (min_le_left _ _)
    have hSmallη:ε≤η i:=(hmin _ (Finset.mem_univ i)).trans (min_le_right _ _)
    have hNotFar:e≠h i:=hηFar i (γ st.1) hi β (fun t ht=>mem_ball.mpr ((hβ t ht).trans_le hSmallη))
    have he0:e=0:=he.resolve_right hNotFar
    subst e
    obtain ⟨j,n,h0,h1⟩:=hδSide i (γ st.1) (γ st.2) ⟨hi,mem_range_self _⟩ ⟨hj,mem_range_self _⟩ ζ β hProj
      (fun t ht=>by rw [←hProj t ht];exact mem_ball.mpr ((hβ t ht).trans_le hSmallδ))
    exact hBad.2 ⟨i,β,hi,hj,hProj,j,n,h0,h1⟩
  · have hEmpty : Bad=∅ := by
      ext st;constructor
      · intro hst
        obtain ⟨i,hi⟩:=mem_iUnion.mp (show γ st.1∈⋃i,K i from hst.1.1)
        exact False.elim (hm ⟨i,Finset.mem_univ _⟩)
      · simp
    rw [show {st:I×I|_}=Bad from rfl,hEmpty]
    exact finite_empty

end GeneralMultibrot.CanonicalActualSewnFiniteGaps
