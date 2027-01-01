/-
Private general-degree Multibrot AL. The complete sorted sewn
side marks really are exactly the genuine physical ray accesses
in the common cap, not arbitrary prime-end labels. Continuous
physical landed rays pushed through the actual cap homeomorphism
have actual ordinary access phases. The true degree-one transport
identifies these phases up to exactly the same integer deck.
-/
module
public import GeneralMultibrot.CanonicalActualConstructSewnPairedIsland
public import GeneralMultibrot.CanonicalActualConsecutiveMarkTransport

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.CanonicalActualSewnFiniteGaps
open GeneralMultibrot.ActualFilledAccessMarkTransport (real_boundary_int_shift)
noncomputable section
namespace GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
set_option maxHeartbeats 2000000

/-- Real source mark obtained from a genuine external ray,
after its actual physical cap coordinate change. -/
def actualSewnRealRayMarks {d:ℕ}(hd:2≤d)(c:ℂ)(M:Set ℂ)(H:ℂ≃ₜℂ)
    {θ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd θ P h):Set ℝ:=
  {x|∃u p:ℂ,‖u‖=1∧p∈M∧
    Tendsto (rayPt (fun (w:ℂ × ℂ)=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 p)∧
    Tendsto (θ∘H∘rayPt (fun (w:ℂ × ℂ)=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 (R.axisPhase x))}

/-- Actual ordinary phase of a genuine physical landed ray in
the sewn cap. No LC assumption at the physical compact island. -/
theorem actual_sewn_landed_ray_ordinary_phase {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K:Set ℂ}{φ θ:ℂ→ℂ}(H:ℂ≃ₜℂ)(E:ExteriorPair (H '' K) φ θ)(hK:IsCompact K)
    (hKF:K⊆filledJuliaSet d c){u p:ℂ}(hu:‖u‖=1)(hp:p∈K)
    (hLand:Tendsto (rayPt (fun (w:ℂ × ℂ)=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 p)):
    ∃q:ℂ,‖q‖=1∧Tendsto (θ∘H∘rayPt (fun (w:ℂ × ℂ)=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 q):=by
  let γ:=extendLanding (rayPt (fun (w:ℂ × ℂ)=>globalChi d hd w.1 w.2) c u) p
  have hγ:Continuous γ:=continuous_extendLanding (continuousOn_ray hd (globalChart d hd) hc hu) hLand
  have hγ0:γ 0=p:=by simp [γ,extendLanding]
  have hOut:∀t∈Ioc (0:ℝ) 1,(H∘γ) t∈(H '' K)ᶜ:=by
    intro t ht
    rintro ⟨z,hz,he⟩
    have he':z=γ t:=H.injective he
    rw [he'] at hz
    change extendLanding _ p t∈K at hz
    rw [extendLanding,if_pos ht.1] at hz
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht.1 (hKF hz)
  obtain ⟨q,hq,hL,_⟩:=actual_landed_arc_direction E (hK.image H.continuous)
    (H.continuous.comp hγ) (show (H∘γ) 0∈H '' K from by change H (γ 0)∈H '' K;rw [hγ0];exact mem_image_of_mem _ hp) hOut
  refine ⟨q,hq,hL.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [Function.comp_def,γ,extendLanding,show 0<t from ht]

/-- All genuine physical external ray tails to a selected fine
compact island are actually in the sewn complement, whenever
the deleted union is the actual cap image of compact filled
Julia material. The whole cap physical inverse identity holds
along the tails. -/
theorem actual_fine_sewn_ray_tail {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Y₀ K₀ Z M:Set ℂ}(A:FilledEnd Y₀ K₀)(hM:M⊆K₀)(hZF:Z⊆filledJuliaSet d c)
    {u p:ℂ}(hu:‖u‖=1)(hp:p∈M)
    (hLand:Tendsto (rayPt (fun (w:ℂ × ℂ)=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 p)):
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      let γ:=rayPt (fun (w:ℂ × ℂ)=>globalChi d hd w.1 w.2) c u t
      A.H γ∈A.D\A.H '' Z∧A.Q (A.H γ)=γ:=by
  have hV:=A.Vjordan.isOpen.mem_nhds (A.KV (hM hp))
  filter_upwards [self_mem_nhdsWithin,hLand.eventually hV] with t ht hVt
  refine ⟨⟨A.HV (mem_image_of_mem _ hVt),?_⟩,A.QH hVt⟩
  rintro ⟨z,hz,he⟩
  have hEq:z=rayPt (fun (w:ℂ × ℂ)=>globalChi d hd w.1 w.2) c u t:=A.H.injective he
  rw [hEq] at hz
  exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht (hZF hz)

/-- Exact source and target ordinary mark sets under the true
degree-one transport. This does not merely identify the physical
landing point of the ray; it retains the entire ray access.
-/
theorem actual_sewn_real_marks_transport {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K M X Y:Set ℂ}(H:ℂ≃ₜℂ)(hK:IsCompact K)(hKF:K⊆filledJuliaSet d c)(hMK:M⊆K)
    {φ θ φ' θ' P Q J:ℂ→ℂ}{h k:ℝ}
    (E:ExteriorPair (H '' K) φ θ)(E':ExteriorPair K φ' θ')
    (A:UniversalEnd X (𝓝ˢ (H '' K)) θ P h)(hX:X⊆(H '' K)ᶜ)
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ' Q k)
    (T:EndTransport P Q J h k)
    (hTail:∀u p:ℂ,‖u‖=1→p∈M→
      Tendsto (rayPt (fun (w:ℂ × ℂ)=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 p)→
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        let γ:=rayPt (fun (w:ℂ × ℂ)=>globalChi d hd w.1 w.2) c u t
        H γ∈X∧J (H γ)=γ):
    ∀x:ℝ,x∈actualSewnRealRayMarks hd c M H R↔T.k x∈actualRealRayMarks hd c M R':=by
  have hMap(u p:ℂ)(hu:‖u‖=1)(hp:p∈M)
      (hLand:Tendsto (rayPt (fun (w:ℂ × ℂ)=>globalChi d hd w.1 w.2) c u) (𝓝[>] 0) (𝓝 p))
      (x:ℝ){w:ℂ}
      (hS:Tendsto (θ∘H∘rayPt (fun (v:ℂ × ℂ)=>globalChi d hd v.1 v.2) c u) (𝓝[>] 0) (𝓝 (R.axisPhase x)))
      (hT:Tendsto (θ'∘rayPt (fun (v:ℂ × ℂ)=>globalChi d hd v.1 v.2) c u) (𝓝[>] 0) (𝓝 w)):
      w=R'.axisPhase (T.k x):=by
    have hτ:=hTail u p hu hp hLand
    have hT':Tendsto (θ'∘J∘H∘rayPt (fun (v:ℂ × ℂ)=>globalChi d hd v.1 v.2) c u) (𝓝[>] 0) (𝓝 w):=by
      refine hT.congr' ?_
      filter_upwards [hτ] with t ht
      simp only [Function.comp_apply]
      rw [ht.2]
    exact actual_ray_intrinsic_mark_cover_transport (Y':=Y) E E' hX A.af R R' T.m T.c T.low x
      (hτ.mono fun _ ht=>ht.1) hS hT'
  intro x;constructor
  · rintro ⟨u,p,hu,hp,hL,hS⟩
    obtain ⟨w,hw,hT⟩:=actual_global_landed_ray_ordinary_phase hd hc E' hK hKF hu (hMK hp) hL
    exact ⟨u,p,hu,hp,hL,(hMap u p hu hp hL x hS hT) ▸ hT⟩
  · rintro ⟨u,p,hu,hp,hL,hT⟩
    obtain ⟨w,hw,hS⟩:=actual_sewn_landed_ray_ordinary_phase hd hc H E hK hKF hu (hMK hp) hL
    obtain ⟨a,ha⟩:=R.axisPhase_onto_sphere hw
    have hS':Tendsto (θ∘H∘rayPt (fun (v:ℂ × ℂ)=>globalChi d hd v.1 v.2) c u) (𝓝[>] 0) (𝓝 (R.axisPhase a)):=by rw [ha];exact hS
    have he:=hMap u p hu hp hL a hS' hT
    obtain ⟨n,hn⟩:=R'.axisPhase_fibers.mp he.symm
    have hx:x=a+n:=T.km.injective (hn.trans (real_boundary_int_shift T a n).symm)
    exact ⟨u,p,hu,hp,hL,by rw [hx,R.axisPhase_period];exact hS'⟩

/-- Consequently the independently constructed exact sewn real
list is the full true ray mark set, INCLUDING every deck turn.
-/
theorem actual_sewn_sorted_marks_exact {d:ℕ}(hd:2≤d){c:ℂ}
    {K M X:Set ℂ}{Q θ:ℂ→ℂ}{k:ℝ}{m:ℕ}{r':ℕ→ℝ}
    (G:SewnPairedIsland hd c K Q k m r')
    (R:ReflectedOrdinaryEnd θ Q k)
    (hMark:∀x:ℝ,x∈actualRealRayMarks hd c M G.R↔G.R.axisPhase x∈G.C)
    (hTransport:∀x:ℝ,x∈actualSewnRealRayMarks hd c M G.H R↔G.T.k x∈actualRealRayMarks hd c M G.R):
    ∀x:ℝ,x∈actualSewnRealRayMarks hd c M G.H R↔∃j:Fin m,∃n:ℤ,x=r' j+n:=by
  intro x
  rw [hTransport,hMark,G.cover]
  constructor
  · rintro ⟨j,n,hj⟩
    refine ⟨j,n,G.T.km.injective ?_⟩
    rw [real_boundary_int_shift,G.marks]
    exact hj
  · rintro ⟨j,n,rfl⟩
    exact ⟨j,n,by rw [real_boundary_int_shift,G.marks]⟩

end GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
