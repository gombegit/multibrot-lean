/-
Private general-degree Multibrot AL4.3. A small genuine proper
marked gap in the SEWN filled surface is transferred only
locally through its true compact cap, where the physical
projection equals the actual cap homeomorphism inverse.
No global injectivity or preservation of arbitrary sewn loop
classes by this projection is used. The actual degree-one
ordinary end lift keeps the same integer deck and exact
consecutive intervals. The target physical paired-cut theorem
then forces the same PRECISE original sewn marked side.
-/
module
public import GeneralMultibrot.CanonicalActualFinitePairedCutSystem
public import GeneralMultibrot.CanonicalActualGapMarkedClass
public import GeneralMultibrot.ActualFilledAccessMarkTransport

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval Bornology
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualFilledAccessMarkTransport (real_boundary_int_shift)
noncomputable section
namespace GeneralMultibrot.CanonicalActualSewnSmallGapTransfer
set_option maxHeartbeats 2000000

/-- The true degree-one marked transport sends a genuine proper
lower-lower ideal strip path to the proper ideal target path,
keeping both finite real endpoints exactly. -/
theorem actual_transport_proper_same_end {P Q J:ℂ→ℂ}{h k:ℝ}
    (T:EndTransport P Q J h k){A B:Set ℝ}(β:ProperIdealPath h 0 0 A B):
    ∃γ:ProperIdealPath k 0 0 univ univ,
      γ.path 0=(T.k (β.path 0).re:ℂ)∧γ.path 1=(T.k (β.path 1).re:ℂ)∧
      ∀t∈Ioo (0:I) 1,Q (γ.path t)=J (P (β.path t)):=by
  let p:=actualProperPath β
  let g:ℝ→ℂ:=T.T∘p.extend
  have hm:MapsTo p.extend (Ioo 0 1) (S h):=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact β.interior ⟨t,ht.1.le,ht.2.le⟩ ht
  have gc:ContinuousOn g (Ioo 0 1):=T.d.continuousOn.comp p.continuous_extend.continuousOn hm
  have h0:β.path 0=((β.path 0).re:ℂ):=by apply Complex.ext <;> simp [β.start.2]
  have h1:β.path 1=((β.path 1).re:ℂ):=by apply Complex.ext <;> simp [β.finish.2]
  have p0:Tendsto p.extend (𝓝[>] (0:ℝ)) (𝓝[S h] ((β.path 0).re:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have e:=p.continuous_extend.continuousAt (x:=(0:ℝ)).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      have ep:p.extend 0=((β.path 0).re:ℂ):=by rw [Path.extend_zero]; exact h0
      rwa [ep] at e
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      exact hm ht
  have p1:Tendsto p.extend (𝓝[<] (1:ℝ)) (𝓝[S h] ((β.path 1).re:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have e:=p.continuous_extend.continuousAt (x:=(1:ℝ)).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      have ep:p.extend 1=((β.path 1).re:ℂ):=by rw [Path.extend_one]; exact h1
      rwa [ep] at e
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact hm ht
  obtain ⟨γ,hγ0,hγ1,hγ⟩:=actual_complete_strip_path (e:=0) (f:=0) gc (T.m.comp hm)
    ((T.low (β.path 0).re).comp p0) ((T.low (β.path 1).re).comp p1) (by simp) (by simp)
  refine ⟨γ,hγ0,hγ1,?_⟩
  intro t ht
  rw [hγ t ht]
  change Q (T.T (p.extend t))=J (P (β.path t))
  rw [Path.extend_apply _ t.2]
  exact T.c _ (β.interior t ht)

/-- Compact physical cap uniformity. A fixed true homeomorphism
inverse is uniformly continuous over all sufficiently tiny gaps
meeting a compact contact set in a genuine open cap patch. -/
theorem actual_cap_small_image {D O:Set ℂ}(hD:IsCompact D)(hO:IsOpen O)(hDO:D⊆O)
    (J:ℂ→ℂ)(H:ℂ≃ₜℂ)(hJ:∀z∈O,J z=H.symm z)
    {ε:ℝ}(hε:0<ε):
    ∃δ>0,∀p∈D,∀z∈ball p δ,J z∈ball (H.symm p) ε:=by
  obtain ⟨r,hr,hThick⟩:=hD.exists_thickening_subset_open hO hDO
  obtain ⟨R,hR⟩:=hD.isBounded.subset_closedBall (0:ℂ)
  let C:=closedBall (0:ℂ) (R+1)
  have hUC:UniformContinuousOn H.symm C:=(isCompact_closedBall (0:ℂ) (R+1)).uniformContinuousOn_of_continuous H.symm.continuous.continuousOn
  obtain ⟨s,hs,hs'⟩:=Metric.uniformContinuousOn_iff.mp hUC ε hε
  let δ:=min r (min 1 s)
  have hδ:0<δ:=lt_min hr (lt_min one_pos hs)
  refine ⟨δ,hδ,?_⟩
  intro p hp z hz
  have hzO:z∈O:=hThick (Metric.mem_thickening_iff.mpr ⟨p,hp,(mem_ball.mp hz).trans_le (min_le_left _ _)⟩)
  have hpC:p∈C:=closedBall_subset_closedBall (by linarith) (hR hp)
  have hzC:z∈C:=by
    apply mem_closedBall.mpr
    have hpR:=mem_closedBall.mp (hR hp)
    have hzp:= (mem_ball.mp hz).trans_le ((min_le_right r _).trans (min_le_left 1 s))
    exact (dist_triangle z p 0).trans (by linarith)
  rw [hJ z hzO]
  apply mem_ball.mpr
  exact hs' z hzC p hpC ((mem_ball.mp hz).trans_le ((min_le_right r _).trans (min_le_right 1 s)))

/-- Genuine local transfer of every sufficiently short completed
sewn gap, using the exact paired-ray system in its physical
compact original island and the common ordinary marked transition.
The resulting same-side real interval lies in the SEWN source
coordinate, not just at the physical projected circle. -/
theorem actual_sewn_small_gap_same_exact_side
    {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K K':Set ℂ}{Y Y':Set ℂ}{φ θ P Q J:ℂ→ℂ}{h k:ℝ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K)(hKF:K⊆filledJuliaSet d c)(hYK:Y⊆Kᶜ)
    (A:UniversalEnd Y (𝓝ˢ K) θ P h)(R:ReflectedOrdinaryEnd θ P h)
    (T:EndTransport Q P J k h)(H:ℂ≃ₜℂ)
    (hK':K'=H '' K){O U:Set ℂ}(hO:IsOpen O)(hU:IsCompact U)(hUK':U⊆K')(hUO:U⊆O)
    (hJ:∀z∈O,J z=H.symm z)
    {C:Set ℂ}(hC:C.Finite)(Pairs:ActualPairedCutSystem hd c K θ C)
    (hNo:∀j:Fin Pairs.m,(Pairs.pair j).p∉H.symm '' U)
    {m:ℕ}(r r':ℕ→ℝ)
    (hCover:∀x:ℝ,R.axisPhase x∈C↔∃i:Fin m,∃n:ℤ,x=r i+n)
    (hSide:∀x:ℝ,R.axisPhase x∉C→∃i:Fin m,∃n:ℤ,x∈Ioo (r i+n) (r (i+1)+n))
    (hNext:∀i:Fin m,∀n:ℤ,R.axisPhase (r (i+1)+n)∈C)
    (hMarks:∀j:ℕ,T.k (r' j)=r j):
    ∃δ>0,∀p∈U,∀{B B':Set ℝ}(β:ProperIdealPath k 0 0 B B'),
      (∀t∈Ioo (0:I) 1,Q (β.path t)∈ball p δ)→
      R.axisPhase (T.k (β.path 0).re)∉C→R.axisPhase (T.k (β.path 1).re)∉C→
      ∃i:Fin m,∃n:ℤ,(β.path 0).re∈Ioo (r' i+n) (r' (i+1)+n)∧
        (β.path 1).re∈Ioo (r' i+n) (r' (i+1)+n):=by
  have hUphys:IsCompact (H.symm '' U):=hU.image H.symm.continuous
  have hSub:H.symm '' U⊆K:=by
    rw [hK'] at hUK'
    rintro z ⟨w,hw,rfl⟩
    obtain ⟨x,hx,he⟩:=hUK' hw
    rw [←he,H.symm_apply_apply];exact hx
  obtain ⟨ε,hε,hSmall⟩:=Pairs.actual_small_contact_same_side hc E hK hKF hYK A R hC r hCover hSide hNext hUphys hSub hNo
  obtain ⟨δ,hδ,hCap⟩:=actual_cap_small_image hU hO hUO J H hJ hε
  refine ⟨δ,hδ,?_⟩
  intro p hp B B' β hβ hx hy
  obtain ⟨γ,hγ0,hγ1,hγ⟩:=actual_transport_proper_same_end T β
  have hγSmall:∀t∈Ioo (0:I) 1,P (γ.path t)∈ball (H.symm p) ε:=by
    intro t ht
    rw [hγ t ht]
    exact hCap p hp _ (hβ t ht)
  have hx':R.axisPhase (γ.path 0).re∉C:=by rw [hγ0,ofReal_re];exact hx
  have hy':R.axisPhase (γ.path 1).re∉C:=by rw [hγ1,ofReal_re];exact hy
  obtain ⟨i,n,hxI,hyI⟩:=hSmall (H.symm p) (mem_image_of_mem _ hp) γ hγSmall hx' hy'
  rw [hγ0,ofReal_re] at hxI
  rw [hγ1,ofReal_re] at hyI
  have backward (x:ℝ)(hx:T.k x∈Ioo (r i+n) (r (i+1)+n)):x∈Ioo (r' i+n) (r' (i+1)+n):=by
    have hL:T.k (r' i+n)=r i+n:=by rw [real_boundary_int_shift T,hMarks]
    have hR:T.k (r' (i+1)+n)=r (i+1)+n:=by rw [real_boundary_int_shift T,hMarks]
    exact ⟨T.km.lt_iff_lt.mp (by rw [hL];exact hx.1),T.km.lt_iff_lt.mp (by rw [hR];exact hx.2)⟩
  exact ⟨i,n,backward _ hxI,backward _ hyI⟩

end GeneralMultibrot.CanonicalActualSewnSmallGapTransfer
