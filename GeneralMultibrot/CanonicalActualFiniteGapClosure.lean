/-
Private general-degree Multibrot. Full actual short contact-gap
side triviality once every fine hole has its true finite actual
paired landed-ray cusp marks. The positive-time path is the
literal affine subpath of the original continuous physical
curve. Compactness, true finite cusp-free cut neighborhoods,
and actual low ordinary covering disallow any short essential
gap, including infinitely accumulating tiny excursions. No
same-circular-side premise or finite enumeration is used.
-/
module
public import GeneralMultibrot.CanonicalActualFinitePairedCutSystem
public import GeneralMultibrot.CanonicalActualFineShortGaps

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
set_option maxHeartbeats 2800000

/-- A proper strip path captured in the uniform genuine low
collar cannot have its far endpoint on the upper line. -/
theorem actual_small_lift_not_far {K Y:Set ℂ} {φ θ P:ℂ→ℂ} {h:ℝ}
    (E:ExteriorPair K φ θ) (hK:IsCompact K) (hYK:Y⊆Kᶜ)
    (A:UniversalEnd Y (𝓝ˢ K) θ P h) (R:ReflectedOrdinaryEnd θ P h) :
    ∃ δ>0,∀ p∈K,∀ {e:ℝ} {J L:Set ℝ} (β:ProperIdealPath h 0 e J L),
      (∀ t∈Ioo (0:I) 1,P (β.path t)∈ball p δ)→e≠h := by
  obtain ⟨δ,hδ,hO⟩:=actual_uniform_small_lift_oscillation E hK hYK A R (show (0:ℝ)<1 by norm_num)
  refine ⟨δ,hδ,fun p hp e J L β hβ he=>?_⟩
  have hLow:∀ t∈Ioo (0:I) 1,β.path t∈S R.ρ := (hO p hp β hβ).1
  let ξ:=actualProperPath β
  have hlim:Tendsto (fun t:ℝ=>(ξ.extend t).im) (𝓝[<] 1) (𝓝 e) := by
    have hh : (ξ.extend 1).im=e := by rw [Path.extend_one];exact β.finish.2
    have hl := ((continuous_im.comp ξ.continuous_extend).continuousAt (x:=(1:ℝ))).tendsto.mono_left
      (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    change Tendsto (fun t:ℝ=>(ξ.extend t).im) (𝓝[<] 1) (𝓝 ((ξ.extend 1).im)) at hl
    rwa [hh] at hl
  have hBound:∀ᶠ t:ℝ in 𝓝[<] 1,(ξ.extend t).im≤R.ρ := by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hLow _ ht).2.le
  have hle:e≤R.ρ:=le_of_tendsto hlim hBound
  exact (not_le_of_gt R.ρlt) (he.symm.le.trans hle)

/-- A literal normalized open contact gap between true compact
islands, with exact physical affine parametrization. -/
def actualContactSubpath (γ:C(I,ℂ)) (st:I×I) : Path (γ st.1) (γ st.2) :=
  ⟨⟨γ∘Icc.convexComb st.1 st.2,γ.continuous.comp (Icc.continuous_convexComb st.1 st.2)⟩,
    by simp,by simp⟩

lemma actual_contact_affine_mem_open {s t v:I} (hst:s<t) (hv:v∈Ioo (0:I) 1) :
    Icc.convexComb s t v∈Ioo s t := by
  change (s:ℝ)<(Icc.convexComb s t v:I) ∧ ((Icc.convexComb s t v:I):ℝ)<(t:ℝ)
  rw [Icc.coe_convexComb]
  have hs:(s:ℝ)<(t:ℝ):=hst
  have hv0:(0:ℝ)<(v:ℝ):=hv.1
  have hv1:(v:ℝ)<1:=hv.2
  exact ⟨by nlinarith [mul_pos (sub_pos.mpr hs) hv0],
    by nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hv1)]⟩

/-- Finiteness of all actual non-side-trivial contact gaps, with
every side label obtained from the COMPLETE actual finite mark
list and true physical paired ray system. Small proper returns
are captured in the lower collar; their endpoint ordinary phases
are not cusp marks; true companion cuts and small connected
oscillation force the same real translated interval. -/
theorem actual_finite_all_nontrivial_marked_gaps {d:ℕ} (hd:2≤d)
    {c:ℂ} (hc:c∈multibrotSet d) {m:ℕ} (K M:Fin m→Set ℂ)
    {Y Cusp:Set ℂ} {φ θ P:Fin m→ℂ→ℂ} {h:Fin m→ℝ}
    (H:Sys Y (fun i=>𝓝ˢ (K i)) P h) (hY:IsOpen Y)
    (E:∀ i,ExteriorPair (K i) (φ i) (θ i))
    (hK:∀ i,IsCompact (K i)) (hKF:∀ i,K i⊆filledJuliaSet d c)
    (hMK:∀ i,M i⊆K i) (hMC:∀ i,M i⊆Cusp)
    (hMeet:∀ {i j},i≠j→K i∩K j⊆Cusp)
    (hYK:∀ i,Y⊆(K i)ᶜ)
    (A:∀ i,UniversalEnd Y (𝓝ˢ (K i)) (θ i) (P i) (h i))
    (R:∀ i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    (C:Fin m→Set ℂ) (hC:∀ i,(C i).Finite)
    (Q:∀ i,ActualPairedCutSystem hd c (K i) (θ i) (C i))
    (hPairC:∀ i j,((Q i).pair j).p∈Cusp)
    (b:Fin m→ℕ) (r:Fin m→ℕ→ℝ)
    (hlt:∀ (i:Fin m) (j:ℕ), j < b i → r i j < r i (j+1))
    (hper:∀ i,r i (b i)=r i 0+1)
    (hMark:∀ i x,x∈actualRealRayMarks hd c (M i) (R i)↔(R i).axisPhase x∈C i)
    (hCover:∀ i x,(R i).axisPhase x∈C i↔∃ j:Fin (b i),∃ n:ℤ,x=r i j+n)
    (hSide:∀ i x,(R i).axisPhase x∉C i→∃ j:Fin (b i),∃ n:ℤ,x∈Ioo (r i j+n) (r i (j+1)+n))
    (hNext:∀ i (j:Fin (b i)) (n:ℤ),(R i).axisPhase (r i (j+1)+n)∈C i)
    (γ:C(I,ℂ)) (hNo:∀t,γ t∉Cusp)
    (hγ:∀ t:I,γ t∉⋃ i,K i→γ t∈Y) :
    {st:I×I|st∈actualContactGaps (γ⁻¹' (⋃ i,K i))∧
      ¬∃ i:Fin m,∃ β:ProperIdealPath (h i) 0 0 univ univ,
        γ st.1∈K i∧γ st.2∈K i∧
        (∀ t∈Ioo (0:I) 1,P i (β.path t)=γ (Icc.convexComb st.1 st.2 t))∧
        ∃ j:Fin (b i),∃ n:ℤ,(β.path 0).re∈Ioo (r i j+n) (r i (j+1)+n)∧
          (β.path 1).re∈Ioo (r i j+n) (r i (j+1)+n)}.Finite := by
  classical
  let Bad := {st:I×I|st∈actualContactGaps (γ⁻¹' (⋃ i,K i))∧
      ¬∃ i:Fin m,∃ β:ProperIdealPath (h i) 0 0 univ univ,
        γ st.1∈K i∧γ st.2∈K i∧
        (∀ t∈Ioo (0:I) 1,P i (β.path t)=γ (Icc.convexComb st.1 st.2 t))∧
        ∃ j:Fin (b i),∃ n:ℤ,(β.path 0).re∈Ioo (r i j+n) (r i (j+1)+n)∧
          (β.path 1).re∈Ioo (r i j+n) (r i (j+1)+n)}
  let D:=fun i=>K i∩range γ
  have hD:∀ i,IsCompact (D i):=fun i=>(hK i).inter_right (isCompact_range γ.continuous).isClosed
  have hDNo (i:Fin m) (j:Fin (Q i).m):((Q i).pair j).p∉D i:=by
    rintro ⟨_,t,ht⟩
    exact hNo t (ht.symm ▸ hPairC i j)
  choose δ hδ hδSide using fun i=>(Q i).actual_small_contact_same_side hc
    (E i) (hK i) (hKF i) (hYK i) (A i) (R i) (hC i) (r i)
    (hCover i) (hSide i) (hNext i) (hD i) (show D i⊆K i from inter_subset_left) (hDNo i)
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
    have hζ (t:I) (ht:t∈Ioo (0:I) 1) : ζ t∈Y :=
      hγ _ (hst.2.2.2 _ (actual_contact_affine_mem_open hst' ht))
    have hp:γ st.1∉M i:=fun e=>hNo _ (hMC i e)
    have hq:γ st.2∉M i:=fun e=>hNo _ (hMC i e)
    have hs (i:Fin m) (x:ℝ) (hx:x∉actualRealRayMarks hd c (M i) (R i)) :=
      hSide i x (fun hc=>hx ((hMark i x).mpr hc))
    obtain ⟨x,y,j,k,n,p,hx,hy,T,T',L,e,β,hβ0,hβ,hClass⟩ :=
      actual_completed_gap_full_side_class hd hc H hY E hK hKF hMK hYK R b r hs ζ hi hp hj hq hζ
    have hPhys (t:I) (ht:t∈Ioo (0:I) 1) : dist (P i (β.path t)) (γ st.1)<ε := by
      rw [hβ t ht]
      change dist (γ (Icc.convexComb st.1 st.2 t)) (γ st.1)<ε
      apply hUC
      have hh₁:Icc.convexComb st.1 st.2 t≥st.1:=Icc.le_convexComb hst'.le t
      have hh₂:Icc.convexComb st.1 st.2 t≤st.2:=Icc.convexComb_le hst'.le t
      change dist ((Icc.convexComb st.1 st.2 t:I):ℝ) (st.1:ℝ)<τ
      have hh₁r : (st.1:ℝ)≤ ((Icc.convexComb st.1 st.2 t:I):ℝ) := hh₁
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hh₁r)]
      linarith [hLen.trans_le (min_le_right sig τ),show ((Icc.convexComb st.1 st.2 t:I):ℝ)≤(st.2:ℝ) from hh₂]
    have hεη:ε≤η i:=(hmin i (Finset.mem_univ _)).trans (min_le_right _ _)
    have hεδ:ε≤δ i:=(hmin i (Finset.mem_univ _)).trans (min_le_left _ _)
    have hFar := hηFar i (γ st.1) hi β (fun t ht=>(hPhys t ht).trans_le hεη)
    rcases hClass with ⟨_,he,a,hEnd,_⟩|⟨he,_,_,_⟩
    · subst e
      have hxN:(R i).axisPhase (β.path 0).re∉C i := by
        rw [hβ0];simp only [Complex.ofReal_re]
        exact actual_sorted_interval_mark_free (R i) (r i) (hlt i) (hper i) (hCover i) hx
      have hyN:(R i).axisPhase (β.path 1).re∉C i := by
        rw [hEnd]
        change (R i).axisPhase (y-(a:ℝ))∉C i
        rw [show y-(a:ℝ)=y+((-a:ℤ):ℝ) by push_cast;ring,(R i).axisPhase_period]
        exact actual_sorted_interval_mark_free (R i) (r i) (hlt i) (hper i) (hCover i) hy
      have hD₀:γ st.1∈D i:=⟨hi,mem_range_self _⟩
      have hSame:=hδSide i (γ st.1) hD₀ β (fun t ht=>(hPhys t ht).trans_le hεδ) hxN hyN
      exact hBad.2 ⟨i,β,hi,hj,hβ,hSame⟩
    · exact hFar he
  · have hEmpty : Bad=∅ := by
      ext st;constructor
      · intro hst
        obtain ⟨i,hi⟩:=mem_iUnion.mp (show γ st.1∈⋃i,K i from hst.1.1)
        exact False.elim (hm ⟨i,Finset.mem_univ _⟩)
      · simp
    rw [show {st:I×I|_}=Bad from rfl,hEmpty]
    exact finite_empty

end GeneralMultibrot.CanonicalFullContinuum
