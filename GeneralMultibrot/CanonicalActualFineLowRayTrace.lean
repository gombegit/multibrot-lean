/-
Private general-degree Multibrot AL6.3. For the complete finite
family of actual old marked physical rays in a genuine fine
one-hole exterior, every sufficiently low fine-lift intersection
with one of these traces is within a prescribed real error of its
unique translated actual fine mark. The tail exclusion follows
from compactness and the true AF low filter, not from merely
circular data or assumed radial geometry.
-/
module
public import GeneralMultibrot.CanonicalActualOneHoleVerticalCut
public import GeneralMultibrot.CanonicalActualMarkedSectorRectangle

@[expose] public section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1800000

/-- Complete actual upper/lower lift of a physical marked access
in a true fine one-hole domain, with the finite lower real mark
derived by its actual ordinary phase. -/
theorem actual_fine_mark_trace_lift {A Y:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}
    (hY:IsOpen Y)(E:ExteriorPair A φ θ)(hYA:Y⊆Aᶜ)
    (F:AF Y (𝓝ˢ A) P h)(R:ReflectedOrdinaryEnd θ P h)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    {γ:ℝ→ℂ}(γc:Continuous γ)(γm:MapsTo γ (Ioo 0 1) Y)
    {a:ℝ}(hPhase:Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase a))):
    ∃ ζ:ℝ→ℂ,ContinuousOn ζ (Ioo 0 1)∧MapsTo ζ (Ioo 0 1) (S h)∧
      (∀t∈Ioo 0 1,P (ζ t)=γ t)∧Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (a:ℂ)):=by
  obtain ⟨ζ,ζc,ζm,ζp⟩:=actual_AF_open_access_lift hY F γc.continuousOn γm
  obtain ⟨b,hb,hζ⟩:=actual_one_hole_access_lift_lower_limit E hYA F R hFib γc.continuousOn ζc ζm ζp
    (R.axisPhase_norm a) hPhase
  obtain ⟨n,hn⟩:=R.axisPhase_fibers.mp hb
  -- The fiber lemma expresses the second real mark as the first plus one integer.
  let ξ:ℝ→ℂ:=fun t=>ζ t+n
  refine ⟨ξ,ζc.add continuousOn_const,fun t ht=>add_mem (ζm ht) n,?_,?_⟩
  · intro t ht;change P (ζ t+n)=γ t;rw [F.per (ζm ht) n,ζp t ht]
  · have ht: Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 ((b:ℂ)+n)):=
      (hζ.mono_right nhdsWithin_le_nhds).add_const (n:ℂ)
    simpa [hn] using ht

/-- One actual landed trace: near the fine compact hole every
intersection admits the SAME translated lift of its true initial
ray tail and hence lies uniformly close to that mark. -/
theorem actual_fine_low_trace_translation {A Y:Set ℂ}{P:ℂ→ℂ}{h:ℝ}
    (F:AF Y (𝓝ˢ A) P h)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    {γ ζ:ℝ→ℂ}(γc:Continuous γ)(γout:∀s∈Ioc (0:ℝ) 1,γ s∉A)
    (ζm:MapsTo ζ (Ioo 0 1) (S h))(ζp:∀s∈Ioo 0 1,P (ζ s)=γ s)
    {a ε:ℝ}(hε:0<ε)(hζ:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (a:ℂ))):
    ∃δ>0,∀z∈S h,z.im<δ→∀s∈Ioo (0:ℝ) 1,P z=γ s→
      ∃n:ℤ,z=ζ s+n∧|z.re-(a+(n:ℝ))|<ε:=by
  have hEv:∀ᶠ s:ℝ in 𝓝[>] 0,|(ζ s).re-a|<ε:=by
    have hn:∀ᶠ y:ℝ in 𝓝 a,y∈ball a ε:=ball_mem_nhds _ hε
    filter_upwards [((continuous_re.tendsto (a:ℂ)).comp hζ).eventually hn] with s hs
    simpa [mem_ball,Real.dist_eq] using hs
  obtain ⟨W,hW,hE⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hEv
  obtain ⟨η,hη,hηW⟩:=Metric.mem_nhds_iff.mp hW
  let v:=min η 1/2
  have hv:0<v:=half_pos (lt_min hη one_pos)
  have hvη:v<η:=(half_lt_self (lt_min hη one_pos)).trans_le (min_le_left _ _)
  have hv1:v<1:=(half_lt_self (lt_min hη one_pos)).trans_le (min_le_right _ _)
  let L:=γ '' Icc v 1
  have hL:IsCompact L:=isCompact_Icc.image γc
  have hAL:A⊆Lᶜ:=by
    rintro z hz ⟨s,hs,rfl⟩
    exact γout s ⟨hv.trans_le hs.1,hs.2⟩ hz
  obtain ⟨δ,hδ,hLow⟩:=F.low Lᶜ (hL.isClosed.isOpen_compl.mem_nhdsSet.mpr hAL)
  refine ⟨δ,hδ,?_⟩
  intro z hz hzi s hs he
  have hsv:s<v:=by
    by_contra! h
    exact hLow z hz hzi ⟨s,⟨h,hs.2.le⟩,he.symm⟩
  have hsη:s∈ball (0:ℝ) η:=by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs.1];exact hsv.trans hvη
  have hsmall:|(ζ s).re-a|<ε:=hE ⟨hηW hsη,hs.1⟩
  obtain ⟨n,hn⟩:=hFib _ (ζm hs) z hz ((ζp s hs).trans he.symm)
  refine ⟨n,hn,?_⟩
  rw [hn]
  simpa [Complex.add_re,intCast_re,show (ζ s).re+(n:ℝ)-(a+(n:ℝ))=(ζ s).re-a by ring] using hsmall

/-- Uniform actual fine-ray localization, all finitely many old
physical rays simultaneously. The chosen lifts and complete
ordinary mark list can be obtained from the previous theorem. -/
theorem actual_finite_fine_low_trace_translation {m:ℕ}{A Y:Set ℂ}{P:ℂ→ℂ}{h:ℝ}
    (F:AF Y (𝓝ˢ A) P h)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    (γ ζ:Fin m→ℝ→ℂ)(a:Fin m→ℝ)
    (γc:∀i,Continuous (γ i))(γout:∀i,∀s∈Ioc (0:ℝ) 1,γ i s∉A)
    (ζm:∀i,MapsTo (ζ i) (Ioo 0 1) (S h))(ζp:∀i,∀s∈Ioo 0 1,P (ζ i s)=γ i s)
    (hζ:∀i,Tendsto (ζ i) (𝓝[>] (0:ℝ)) (𝓝 (a i:ℂ))) {ε:ℝ}(hε:0<ε):
    ∃δ>0,∀i,∀z∈S h,z.im<δ→∀s∈Ioo (0:ℝ) 1,P z=γ i s→
      ∃n:ℤ,z=ζ i s+n∧|z.re-(a i+(n:ℝ))|<ε:=by
  classical
  have H(i:Fin m):=actual_fine_low_trace_translation F hFib (γc i) (γout i) (ζm i) (ζp i) hε (hζ i)
  choose d hd hD using H
  by_cases hm:(Finset.univ:Finset (Fin m)).Nonempty
  · obtain ⟨i,_,hi⟩:=Finset.exists_min_image Finset.univ d hm
    exact ⟨d i,hd i,fun j z hz hzδ=>hD j z hz (hzδ.trans_le (hi j (Finset.mem_univ _)))⟩
  · exact ⟨1,one_pos,fun i=>False.elim (hm ⟨i,Finset.mem_univ _⟩)⟩

end GeneralMultibrot.CanonicalFullContinuum
