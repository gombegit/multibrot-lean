/- Reconstructed after cloud filesystem rollback. All added source is pending
kernel verification. Exact full rectangle and compact proper homotopy, no
physical Julia boundary extension. -/
module
public import GeneralMultibrot.ActualALFullRectangleProperSlide
public import GeneralMultibrot.ActualOpenSquareProperCore
public import GeneralMultibrot.CanonicalActualProperClassHomotopySplit
public import GeneralMultibrot.CanonicalActualInternalGapReplacement
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualOpenSquareProperCore
open GeneralMultibrot.CanonicalActualIntrinsicPathImage
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1800000

theorem actual_AL_full_rectangle_proper_slide_literal
    {ι:Type*}{Y:Set ℂ}{K:ι→Set ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y (fun i=>𝓝ˢ (K i)) P h}{a:Arc P h}(M:FullMarkedFlower H a)
    (hKY:∀i,Disjoint (K i) Y)(u v:C(I,ℂ))
    (hu:∀t∈Ioo (0:I) 1,u t∈Bx M.M.R.W)(hv:∀t∈Ioo (0:I) 1,v t∈Bx M.M.R.W)
    (hu0:(u 0).re∈Ioo 0 M.M.R.W∧(u 0).im=0)(hv0:(v 0).re∈Ioo 0 M.M.R.W∧(v 0).im=0)
    (hu1:(u 1).re∈Ioo 0 M.M.R.W∧(u 1).im=1)(hv1:(v 1).re∈Ioo 0 M.M.R.W∧(v 1).im=1):
    ∃ F:I×J→Y,IsProperMap F∧
      ∀s:I,∀t:J,(F (s,t):ℂ)=P a.e (M.M.R.Φ
        ((1-(s:ℝ)) • u ⟨t.1,t.2.1.le,t.2.2.le⟩+(s:ℝ) • v ⟨t.1,t.2.1.le,t.2.2.le⟩)):=by
  let H₀:C(I×I,ℂ):=⟨fun q=>(1-(q.1:ℝ)) • u q.2+(q.1:ℝ) • v q.2,by fun_prop⟩
  let k:=P a.e∘M.M.R.Φ
  have hk:DifferentiableOn ℂ k (Bx M.M.R.W):=(H.af a.e).diff.comp M.M.R.q.d M.M.R.q.m
  have km:MapsTo k (Bx M.M.R.W) Y:=(H.af a.e).maps.comp M.M.R.q.m
  have hB:Convex ℝ (Bx M.M.R.W):=((convex_Ioo _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _ _).linear_preimage Complex.imLm)
  have hm:MapsTo H₀ E (Bx M.M.R.W):=fun q hq=>hB (hu _ hq) (hv _ hq) (one_sub_nonneg q.1) (nonneg q.1) (sub_add_cancel _ _)
  have h0(s:I):(H₀ (s,0)).re∈Ioo 0 M.M.R.W∧(H₀ (s,0)).im=0:=by
    change (((1-(s:ℝ)) • u 0+(s:ℝ) • v 0).re∈Ioo 0 M.M.R.W)∧(((1-(s:ℝ)) • u 0+(s:ℝ) • v 0).im=0)
    constructor
    · rw [Complex.add_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
      exact (convex_Ioo _ _) hu0.1 hv0.1 (one_sub_nonneg s) (nonneg s) (sub_add_cancel _ _)
    · rw [Complex.add_im,Complex.real_smul,Complex.real_smul,Complex.im_ofReal_mul,Complex.im_ofReal_mul,hu0.2,hv0.2];ring
  have h1(s:I):(H₀ (s,1)).re∈Ioo 0 M.M.R.W∧(H₀ (s,1)).im=1:=by
    change (((1-(s:ℝ)) • u 1+(s:ℝ) • v 1).re∈Ioo 0 M.M.R.W)∧(((1-(s:ℝ)) • u 1+(s:ℝ) • v 1).im=1)
    constructor
    · rw [Complex.add_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
      exact (convex_Ioo _ _) hu1.1 hv1.1 (one_sub_nonneg s) (nonneg s) (sub_add_cancel _ _)
    · rw [Complex.add_im,Complex.real_smul,Complex.real_smul,Complex.im_ofReal_mul,Complex.im_ofReal_mul,hu1.2,hv1.2];ring
  have hAvoid:∀B:Set ℂ,IsCompact B→B⊆Y→∀q∉E,∀ᶠ w in 𝓝 q,w∈E→(k∘H₀) w∉B:=by
    intro B hBc hBY q hqE
    have hN(i:ι):Bᶜ∈𝓝ˢ (K i):=hBc.isClosed.isOpen_compl.mem_nhdsSet.mpr
      (fun z hz hzB=>disjoint_left.mp (hKY i) hz (hBY hzB))
    have hEnd:q.2=0∨q.2=1:=by
      rcases eq_or_lt_of_le q.2.2.1 with he|hp
      · exact Or.inl (Subtype.ext he.symm)
      rcases eq_or_lt_of_le q.2.2.2 with he|hp'
      · exact Or.inr (Subtype.ext he)
      exact False.elim (hqE ⟨hp,hp'⟩)
    rcases hEnd with e|e
    · have hq: H₀ q=((H₀ (q.1,0)).re:ℂ):=by
        rw [show q=(q.1,0) from Prod.ext rfl e]
        apply Complex.ext <;> simp [(h0 q.1).2]
      have hL:=full_marked_physical_low M (h0 q.1).1 (hN a.e)
      rw [←hq] at hL
      have hPre:=H₀.continuous.continuousAt.tendsto.eventually (eventually_nhdsWithin_iff.mp hL)
      exact hPre.mono (fun w hw he=>hw (hm he))
    · have hq:H₀ q=((H₀ (q.1,1)).re:ℂ)+Complex.I:=by
        rw [show q=(q.1,1) from Prod.ext rfl e]
        apply Complex.ext <;> simp [(h1 q.1).2]
      have hL:=full_marked_physical_high M (h1 q.1).1 (hN a.f)
      rw [←hq] at hL
      have hPre:=H₀.continuous.continuousAt.tendsto.eventually (eventually_nhdsWithin_iff.mp hL)
      exact hPre.mono (fun w hw he=>hw (hm he))
  obtain ⟨F,hF,hRel⟩:=actual_open_square_compact_avoidance (hk.continuousOn.comp H₀.continuous.continuousOn hm) (km.comp hm) hAvoid
  refine ⟨F,hF,?_⟩
  intro s t
  rw [hRel]
  rfl

end GeneralMultibrot.ActualALMeasuredSelection
