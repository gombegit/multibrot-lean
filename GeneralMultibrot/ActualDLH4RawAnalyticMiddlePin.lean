/- Actual original-vertical inclusion pin at BOTH ends, using
prefix/suffix contact collar propagation rather than assuming the
skipped original physical path stayed in the old host. This joins
the one initially β-pinned J to the SAME measured gap. -/
module
public import GeneralMultibrot.ActualDLH4ActualAnalyticMiddlePin
public import GeneralMultibrot.ActualDLH4ContactAnalyticCollarPropagation
public import GeneralMultibrot.ActualDLH4OriginalVerticalBothOrdinary
public import GeneralMultibrot.ActualDLH4AllSelectedMiddlePin
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALRealizationStep
namespace GeneralMultibrot.ActualDLRealAttachment
local notation "Ipar"=>Ioo (0:ℝ) 1

/-- If the literal first contact is at original zero, the
actual initial old collar supplies the incoming component
without needing an interior old endpoint. -/
theorem actual_H4_raw_zero_contact_near_tail
    (χ:C(I,ℂ)){V:Set ℂ}{t δ:I}(ht:0<t)(hδ:0<δ)
    (hLow:∀v∈Ioo (0:I) δ,χ v∈V):
    ∀ᶠ r in 𝓝[>] (0:ℝ),(actualContactSubpath χ (0,t)).extend r∈V:=by
  let ε:ℝ:=min (1/2) ((δ:ℝ)/2)
  have hε:0<ε:=lt_min (by norm_num) (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hr1:r<1:=(hr.2.trans_le (min_le_left _ _)).trans (by norm_num)
  rw [Path.extend_apply _ ⟨hr.1.le,hr1.le⟩]
  apply hLow
  change 0<Icc.convexComb (0:I) t ⟨r,hr.1.le,hr1.le⟩∧
      Icc.convexComb (0:I) t ⟨r,hr.1.le,hr1.le⟩<δ
  constructor
  · change 0<((Icc.convexComb (0:I) t ⟨r,hr.1.le,hr1.le⟩:I):ℝ)
    simp [Icc.coe_convexComb]
    exact mul_pos hr.1 ht
  · change ((Icc.convexComb (0:I) t ⟨r,hr.1.le,hr1.le⟩:I):ℝ)<(δ:ℝ)
    simp [Icc.coe_convexComb]
    exact (mul_le_of_le_one_right hr.1.le t.2.2).trans_lt
      ((hr.2.trans_le (min_le_right _ _)).trans (half_lt_self hδ))

theorem actual_H4_analytic_middle_pin_from_original_contact_tails
    {ι κ:Type*}{Y Y' W₀ W₁:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k)
    {Q₀ Q₁ L₀ L₁ J inc:ℂ→ℂ}{r₀ r₁:ℝ}{M₀ M₁:Filter ℂ}
    (A₀:AF W₀ M₀ Q₀ r₀)(A₁:AF W₁ M₁ Q₁ r₁)
    (hW₀:IsOpen W₀)(hWY₀:W₀⊆Y')(hW₁:IsOpen W₁)(hWY₁:W₁⊆Y')
    (L₀d:DifferentiableOn ℂ L₀ (S r₀))(L₀m:MapsTo L₀ (S r₀) (S (k b.e)))
    (L₀e:∀z∈S r₀,Q b.e (L₀ z)=Q₀ z)
    (L₀p:∀z∈S r₀,∀n:ℤ,L₀ (z+(n:ℂ))=L₀ z+n)
    (hFib₀:∀z∈S r₀,∀w∈S r₀,Q₀ z=Q₀ w→∃n:ℤ,w=z+n)
    (L₁d:DifferentiableOn ℂ L₁ (S r₁))(L₁m:MapsTo L₁ (S r₁) (S (k b.f)))
    (L₁e:∀z∈S r₁,Q b.f (L₁ z)=Q₁ z)
    (hFib₁:∀z∈S r₁,∀w∈S r₁,Q₁ z=Q₁ w→∃n:ℤ,w=z+n)
    (L₁low:∃ε>0,∀z∈S r₁,z.im<ε→L₁ z∈S (k b.f/2))
    (Jc:ContinuousOn J (S (h a.e)))(Jm:MapsTo J (S (h a.e)) (S (k b.e)))
    (Je:∀z∈S (h a.e),Q b.e (J z)=inc (P a.e z))
    (π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (hJ0:∀ᶠ r in 𝓝[>] (0:ℝ),J ((actualProperPath π).extend r)∈L₀ '' S r₀)
    (hJ1:∀ᶠ r in 𝓝[<] (1:ℝ),J ((actualProperPath π).extend r)∈(b.T'∘ L₁) '' S r₁)
    (χ ω:C(I,ℂ))(χm:∀v∈Ioo (0:I) 1,χ v∈S (k b.e))
    (hω:∀v∈Ioo (0:I) 1,ω v=b.T (χ v))
    {s t:I}(hst:s<t)
    (hNearTail:∀ᶠ r in 𝓝[>] (0:ℝ),(actualContactSubpath χ (s,t)).extend r∈L₀ '' S r₀)
    (hFar:∀ᶠ v in 𝓝[<] t,ω v∈L₁ '' S r₁)
    (hPhys:∀v∈Ioo (0:I) 1,Q b.e ((literalGap χ (s,t)) v)=inc (P a.e (π.path v))):
    ∀v∈Ioo (0:I) 1,J (π.path v)=(literalGap χ (s,t)) v:=by
  let jpath:=actualContactSubpath χ (s,t)
  let wpath:=actualContactSubpath ω (s,t)
  let j:ℝ→ℂ:=jpath.extend
  let w:ℝ→ℂ:=wpath.extend
  let g:ℝ→ℂ:=J∘(actualProperPath π).extend
  have hjm:MapsTo j Ipar (S (k b.e)):=by
    intro r hr
    rw [show j r=jpath ⟨r,hr.1.le,hr.2.le⟩ from Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    have hp:=actual_contact_affine_mem_open hst (show ⟨r,hr.1.le,hr.2.le⟩∈Ioo (0:I) 1 from hr)
    exact χm _ ⟨s.2.1.trans_lt hp.1,hp.2.trans_le t.2.2⟩
  obtain ⟨_,πc,πm,_,_⟩:=actual_H4_proper_marked_limits HS a π
  have gc:ContinuousOn g Ipar:=Jc.comp πc πm
  have gm:MapsTo g Ipar (S (k b.e)):=Jm.comp πm
  have hEq(r:ℝ)(hr:r∈Ipar):Q b.e (g r)=Q b.e (j r):=by
    change Q b.e (J ((actualProperPath π).extend r))=Q b.e (jpath.extend r)
    rw [Je _ (πm hr),Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩,Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    exact (hPhys ⟨r,hr.1.le,hr.2.le⟩ hr).symm
  let u₀:ℂ:=(r₀/2:ℝ)*Complex.I
  have hu₀:u₀∈S r₀:=by
    change 0<u₀.im∧u₀.im<r₀
    simpa [u₀] using And.intro (half_pos A₀.h_pos) (half_lt_self A₀.h_pos)
  have hU₀:IsOpen (L₀ '' S r₀):=by
    rw [←GeneralMultibrot.ActualDLRoofDeckUniqueness.actual_whole_collar_component HT A₀ hW₀ hWY₀ L₀d.continuousOn L₀m L₀e u₀ hu₀]
    exact ((HT.af b.e).diff.continuousOn.isOpen_inter_preimage
      (CanonicalQuadCore.isOpen_S _) hW₀).connectedComponentIn
  have hj0:∀ᶠ r in 𝓝[>] (0:ℝ),j r∈L₀ '' S r₀:=hNearTail
  have hFarPath:∀ᶠ r in 𝓝[<] (1:ℝ),w r∈L₁ '' S r₁:=by
    have hPar:Tendsto (fun v:I=>Icc.convexComb s t v) (𝓝[<] (1:I)) (𝓝[<] t):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using ((Icc.continuous_convexComb s t).tendsto (1:I)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0:I)<1 from zero_lt_one)] with v hv
        exact (actual_contact_affine_mem_open hst hv).2
    have hReal:Tendsto (fun r:ℝ=>Set.projIcc 0 1 zero_le_one r) (𝓝[<] (1:ℝ)) (𝓝[<] (1:I)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hc : Continuous (Set.projIcc (0:ℝ) 1 zero_le_one) := continuous_projIcc
        have ht := (hc.tendsto (1:ℝ)).mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
        rw [show Set.projIcc (0:ℝ) 1 zero_le_one 1 = (1:I) by apply Subtype.ext; simp] at ht
        exact ht
      · filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
        rw [projIcc_of_mem _ ⟨hr.1.le,hr.2.le⟩]
        exact hr.2
    exact (hPar.comp hReal).eventually hFar
  have hj1:∀ᶠ r in 𝓝[<] (1:ℝ),j r∈(b.T'∘ L₁) '' S r₁:=by
    filter_upwards [Ioo_mem_nhdsLT one_pos,hFarPath] with r hr hw
    obtain ⟨z,hz,hzw⟩:=hw
    refine ⟨z,hz,?_⟩
    have hp:=actual_contact_affine_mem_open hst (show ⟨r,hr.1.le,hr.2.le⟩∈Ioo (0:I) 1 from hr)
    have hωj:w r=b.T (j r):=by
      rw [show w r=wpath ⟨r,hr.1.le,hr.2.le⟩ from Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩,
        show j r=jpath ⟨r,hr.1.le,hr.2.le⟩ from Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
      exact hω _ ⟨s.2.1.trans_lt hp.1,hp.2.trans_le t.2.2⟩
    change b.T' (L₁ z)=j r
    rw [hzw,hωj,b.L.l _ (hjm hr)]
  have he:=actual_H4_same_selected_open_middle_lifts HT b A₀ A₁ hW₁ hWY₁ L₀m L₀e L₀p hFib₀
    L₁d L₁m L₁e hFib₁ L₁low gc jpath.continuous_extend.continuousOn gm hjm hEq
    (hJ0.and hj0) (hJ1.and hj1)
  intro v hv
  have hAt:=he (v:ℝ) hv
  change J ((actualProperPath π).extend (v:ℝ))=jpath.extend (v:ℝ) at hAt
  rwa [Path.extend_apply _ v.2,Path.extend_apply _ v.2] at hAt

end GeneralMultibrot.ActualDLRealAttachment
