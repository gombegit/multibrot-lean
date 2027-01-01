/- Exact real mark equality for the same complete physical ray
family in two genuinely nested sewn supports. This is the actual
label dictionary for the compressed small PL pair, not equality
of the landing points alone. -/
module
public import GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
public import GeneralMultibrot.ActualNestedFilledEndInclusion
public import GeneralMultibrot.ActualALPhysicalEmbeddedEnd
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualFilledAccessMarkTransport
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
noncomputable section
namespace GeneralMultibrot.ActualALSamePhysicalSewnMarks
set_option maxHeartbeats 1900000

theorem actual_same_physical_sewn_marks {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Y Y' K K' Z C M:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')
    (J:NestedInclusion A B)(hC:IsCompact C)(hCK:C⊆K)(hCK':C⊆K')
    (hCF:C⊆filledJuliaSet d c)(hM:M⊆C)(hCZ:C⊆Z)(hZF:Z⊆filledJuliaSet d c)
    {θ θ' φ φ' P Q:ℂ→ℂ}{h k:ℝ}
    (E:ExteriorPair (A.H '' C) φ θ)(E':ExteriorPair (B.H '' C) φ' θ')
    (U:UniversalEnd (A.D\A.H '' Z) (𝓝ˢ (A.H '' C)) θ P h)
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ' Q k)
    (T:EndTransport P Q J.G h k):
    ∀x:ℝ,x∈actualSewnRealRayMarks hd c M A.H R↔T.k x∈actualSewnRealRayMarks hd c M B.H R':=by
  have hX:(A.D\A.H '' Z)⊆(A.H '' C)ᶜ:=fun z hz he=>hz.2 ((image_mono hCZ) he)
  have hMap(u p:ℂ)(hu:‖u‖=1)(hp:p∈M)
      (hL:Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 p))
      (x:ℝ){q:ℂ}
      (hS:Tendsto (θ∘A.H∘rayPt (fun w=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 (R.axisPhase x)))
      (hT:Tendsto (θ'∘B.H∘rayPt (fun w=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 q)):
      q=R'.axisPhase (T.k x):=by
    have hTail:=actual_fine_sewn_ray_tail hd hc A (hM.trans hCK) hZF hu hp hL
    have hO:J.O∈𝓝 p:=J.openO.mem_nhds (J.KO (hCK' (hM hp)))
    exact actual_filled_access_mark A B R R' E E' hX U.af T J.phys x
      (by filter_upwards[hTail,hL.eventually hO] with t ht htO;exact ⟨htO,ht.1⟩) hS hT
  intro x
  constructor
  · rintro ⟨u,p,hu,hp,hL,hS⟩
    obtain ⟨q,hq,hT⟩:=actual_sewn_landed_ray_ordinary_phase hd hc B.H E' hC hCF hu (hM hp) hL
    exact ⟨u,p,hu,hp,hL,(hMap u p hu hp hL x hS hT)▸hT⟩
  · rintro ⟨u,p,hu,hp,hL,hT⟩
    obtain ⟨q,hq,hS⟩:=actual_sewn_landed_ray_ordinary_phase hd hc A.H E hC hCF hu (hM hp) hL
    obtain ⟨a,ha⟩:=R.axisPhase_onto_sphere hq
    have hS':Tendsto (θ∘A.H∘rayPt (fun w=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 (R.axisPhase a)):=by rw[ha];exact hS
    have he:=hMap u p hu hp hL a hS' hT
    obtain ⟨n,hn⟩:=R'.axisPhase_fibers.mp he.symm
    have hx:x=a+n:=T.km.injective (hn.trans (real_boundary_int_shift T a n).symm)
    exact ⟨u,p,hu,hp,hL,by rw[hx,R.axisPhase_period];exact hS'⟩

/-- A single exact physical/embedded coordinate transport gives the
whole real marked set equality, by comparing its common actual
small sewn intermediate. Neither of the two marked end lifts is
replaced by a posited circle correspondence. -/
theorem actual_physical_embedded_marks_iff {d:ℕ}(hd:2≤d)(c:ℂ)
    {M:Set ℂ}{H H':ℂ≃ₜℂ}{θ θ' θ₀ P Q R:ℂ→ℂ}{h k l:ℝ}
    (A:ReflectedOrdinaryEnd θ P h)(B:ReflectedOrdinaryEnd θ' Q k)(C:ReflectedOrdinaryEnd θ₀ R l)
    {f g j:ℂ→ℂ}(T₀:EndTransport P Q f h k)(T₁:EndTransport P R g h l)
    (T:EndTransport Q R j k l)
    (hT:∀x:ℝ,T.k (T₀.k x)=T₁.k x)
    (h0:∀x:ℝ,x∈actualSewnRealRayMarks hd c M H A↔T₀.k x∈actualRealRayMarks hd c M B)
    (h1:∀x:ℝ,x∈actualSewnRealRayMarks hd c M H A↔T₁.k x∈actualSewnRealRayMarks hd c M H' C):
    ∀x:ℝ,x∈actualRealRayMarks hd c M B↔T.k x∈actualSewnRealRayMarks hd c M H' C:=by
  intro x
  obtain ⟨a,rfl⟩:=T₀.ks x
  rw[hT,←h0,←h1]

end GeneralMultibrot.ActualALSamePhysicalSewnMarks
