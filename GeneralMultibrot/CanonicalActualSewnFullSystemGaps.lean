/-
Private general-degree Multibrot AL4.3. Exact finite sewn contact
gaps in the FULL genuine end system. The geometry may have only
two compact inner holes, plus the actual outer end. No spurious
third inner hole or ordinary exterior data at the outer end is
required. The actual finite-gap proof is otherwise the checked
local physical cap argument.
-/
module
public import GeneralMultibrot.CanonicalActualSewnFiniteGaps
public import GeneralMultibrot.CanonicalActualTwoInnerGapClass

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalActualSewnFiniteGaps
noncomputable section
namespace GeneralMultibrot.CanonicalActualSewnFullSystemGaps
set_option maxHeartbeats 2400000

/-- Actual completed strip classification at two selected true
inner holes of a full end system, independently of the third
end's type. -/
theorem actual_completed_two_selected_inner_gap_class {ι:Type*}{Y K K':Set ℂ}
    {φ θ φ' θ':ℂ→ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}{N:ι→Filter ℂ}
    (H:Sys Y N P h)(hY:IsOpen Y){i j:ι}
    (Ei:ExteriorPair K φ θ)(Ej:ExteriorPair K' φ' θ')
    (hKi:IsCompact K)(hKj:IsCompact K')(hYi:Y⊆Kᶜ)(hYj:Y⊆K'ᶜ)
    (Ri:ReflectedOrdinaryEnd θ (P i) (h i))(Rj:ReflectedOrdinaryEnd θ' (P j) (h j))
    {p q:ℂ}(γ:Path p q)(hp:p∈K)(hq:q∈K')
    (hγ:∀t∈Ioo (0:I) 1,γ t∈Y):
    ∃f:ℝ,∃β:ProperIdealPath (h i) 0 f univ univ,
      (f=0∨f=h i)∧∀t∈Ioo (0:I) 1,P i (β.path t)=γ t:=by
  obtain ⟨x,hx⟩:=actual_completed_gap_initial_ordinary Ei hKi Ri γ hp (fun t ht=>hYi (hγ t ht))
  obtain ⟨y,hy⟩:=actual_completed_gap_final_ordinary Ej hKj Rj γ hq (fun t ht=>hYj (hγ t ht))
  have hm:MapsTo γ.extend (Ioo (0:ℝ) 1) Y:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hγ _ ht
  obtain ⟨T,T',L,f,β,h0,hProj,hClass⟩:=actual_two_chosen_inner_gap_marked_class H hY Ei Ej hYi hYj Ri Rj x y γ.continuous_extend.continuousOn hm hx hy
  exact ⟨f,β,hClass.elim (fun h=>Or.inl h.2.1) (fun h=>Or.inr h.1),
    fun t ht=>by rw [hProj t ht,Path.extend_apply _ t.2]⟩

/-- Every true complete sewn path avoiding the finite cusp
vertices has FINITELY MANY genuinely nontrivial marked
contact gaps. The source-side same-interval criterion is
proved in the sewn chart itself, via actual local transport
of the physical paired rays. -/
theorem actual_finite_sewn_nontrivial_gaps_full_system {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {m:ℕ}{ι:Type*}(K:Fin m→Set ℂ){Y Cusp:Set ℂ}
    {φ θ:Fin m→ℂ→ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}{N:ι→Filter ℂ}(e:Fin m→ι)
    (H:Sys Y N P h)(hY:IsOpen Y)
    (E:∀i,ExteriorPair (K i) (φ i) (θ i))(hK:∀i,IsCompact (K i))
    (hMeet:∀{i j:Fin m},i≠j→K i∩K j⊆Cusp)(hYK:∀i,Y⊆(K i)ᶜ)
    (A:∀i,UniversalEnd Y (𝓝ˢ (K i)) (θ i) (P (e i)) (h (e i)))
    (R:∀i,ReflectedOrdinaryEnd (θ i) (P (e i)) (h (e i)))
    (b:Fin m→ℕ)(r:Fin m→ℕ→ℝ)
    (B:∀i,SewnPairedIsland hd c (K i) (P (e i)) (h (e i)) (b i) (r i))
    (hCusp:∀i,∀j:Fin (B i).pairs.m,(B i).H ((B i).pairs.pair j).p∈Cusp)
    (γ:C(I,ℂ))(hNo:∀t,γ t∉Cusp)(hγ:∀t:I,γ t∉⋃i,K i→γ t∈Y):
    {st:I×I|st∈actualContactGaps (γ⁻¹' (⋃i,K i))∧
      ¬∃ i:Fin m,∃ β:ProperIdealPath (h (e i)) 0 0 univ univ,
        γ st.1∈K i∧γ st.2∈K i∧
        (∀t∈Ioo (0:I) 1,P (e i) (β.path t)=γ (Icc.convexComb st.1 st.2 t))∧
        ∃j:Fin (b i),∃n:ℤ,(β.path 0).re∈Ioo (r i j+n) (r i (j+1)+n)∧
          (β.path 1).re∈Ioo (r i j+n) (r i (j+1)+n)}.Finite:=by
  classical
  let Bad:={st:I×I|st∈actualContactGaps (γ⁻¹' (⋃i,K i))∧
      ¬∃ i:Fin m,∃ β:ProperIdealPath (h (e i)) 0 0 univ univ,
        γ st.1∈K i∧γ st.2∈K i∧
        (∀t∈Ioo (0:I) 1,P (e i) (β.path t)=γ (Icc.convexComb st.1 st.2 t))∧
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
    obtain ⟨f,β,he,hProj⟩:=actual_completed_two_selected_inner_gap_class H hY (E i) (E i) (hK i) (hK i) (hYK i) (hYK i) (R i) (R i) ζ hi hj hζ
    have hβ (t:I)(ht:t∈Ioo (0:I) 1):dist (P (e i) (β.path t)) (γ st.1)<ε:=by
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
    have hNotFar:f≠h (e i):=hηFar i (γ st.1) hi β (fun t ht=>mem_ball.mpr ((hβ t ht).trans_le hSmallη))
    have he0:f=0:=he.resolve_right hNotFar
    subst f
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

end GeneralMultibrot.CanonicalActualSewnFullSystemGaps
