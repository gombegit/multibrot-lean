/-
Private general-degree Multibrot. At an intermediate residue, the
complete d raw boundary vertices are exactly the fiber of the FULL
old return over its shifted marked beta, not merely forward images
of the remaining absolute tail. This is the old attachment-fiber
identity needed for every shifted parent in Phase A.
-/
module
public import GeneralMultibrot.ActualCompleteRawStrip
public import GeneralMultibrot.ActualArbitraryChildPhaseNoncut

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualArbitraryChildPhaseNoncut
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualLittleConnected
noncomputable section
namespace GeneralMultibrot.ActualRawStripRelativeFiber
set_option maxHeartbeats 1500000

/-- The initial critical-value phase maps one-to-one under any
shorter intermediate residue shift, by the actual noncritical
homeomorphism through the full return tail. -/
theorem actual_value_phase_shift_inj {d n i:ℕ} (hd:2≤d) (hn:0<n) (hi:i<n)
    {c:ℂ} (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀ k:ℕ,0<k→k<n→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L) :
    InjOn ((criticalIter d c)^[i]) (criticalIter d c '' littleFill L) := by
  let f:=criticalIter d c
  by_cases h:i=0
  · subst i;simpa only [iterate_zero] using (injective_id.injOn:InjOn id (f '' littleFill L))
  · have hN:1<n:=by omega
    obtain ⟨e,hMap⟩:=actual_positive_little_phase_homeomorph hd hn (show 0<1 by decide) hN L hU hVc hVb hVf hSkip h0
    intro u hu v hv he
    have he':f^[n-1] u=f^[n-1] v:=by
      calc
        f^[n-1] u=f^[n-1-i] (f^[i] u):=by rw [←iterate_add_apply,show n-1-i+i=n-1 by omega]
        _=f^[n-1-i] (f^[i] v):=congrArg (f^[n-1-i]) he
        _=f^[n-1] v:=by rw [←iterate_add_apply,show n-1-i+i=n-1 by omega]
    have hu':u∈f^[1] '' littleFill L:=by simpa only [iterate_one] using hu
    have hv':v∈f^[1] '' littleFill L:=by simpa only [iterate_one] using hv
    have hE:e ⟨u,hu'⟩=e ⟨v,hv'⟩:=Subtype.ext ((hMap ⟨u,hu'⟩).trans (he'.trans (hMap ⟨v,hv'⟩).symm))
    exact congrArg Subtype.val (e.injective hE)

/-- On an actual intermediate phase, the remaining-return fiber over
q equals the entire-return fiber over its shifted q. Both directions
are genuine: the converse uses actual injectivity on the critical-
value little filled phase. -/
theorem actual_value_phase_relative_fiber_eq {d n i:ℕ} (hd:2≤d) (hn:0<n) (hi:i<n)
    {c q:ℂ} (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀ k:ℕ,0<k→k<n→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hq:q∈criticalIter d c '' littleFill L) :
    let C:=(criticalIter d c)^[i+1] '' littleFill L
    {z|z∈C∧(criticalIter d c)^[n-i] z=q}=
      {z|z∈C∧(criticalIter d c)^[n] z=(criticalIter d c)^[i] q} := by
  dsimp only
  let f:=criticalIter d c
  let K:=littleFill L
  let C:=f^[i+1] '' K
  have hInv:MapsTo (f^[n]) K K:=by
    intro z hz
    have e:f^[n] z∈f^[n] '' K:=mem_image_of_mem _ hz
    change (criticalIter d c)^[n] z∈(criticalIter d c)^[n] '' littleFill L at e
    rw [actual_return_image_little_fill hd L hU hVc hVb h0] at e
    exact e
  have hRem:MapsTo (f^[n-i]) C (f '' K):=by
    rintro z ⟨w,hw,rfl⟩
    have he:f^[n-i] (f^[i+1] w)=f (f^[n] w):=by
      rw [←iterate_add_apply,show n-i+(i+1)=(n+1) by omega,iterate_succ_apply']
    rw [he]
    exact mem_image_of_mem f (hInv hw)
  have hInj:=actual_value_phase_shift_inj hd hn hi L hU hVc hVb hVf hSkip h0
  have hCompose(z:ℂ):f^[i] (f^[n-i] z)=f^[n] z:=by rw [←iterate_add_apply,show i+(n-i)=n by omega]
  ext z;constructor
  · rintro ⟨hz,hF⟩
    refine ⟨hz,?_⟩
    change f^[n] z=f^[i] q
    change f^[n-i] z=q at hF
    rw [←hCompose,hF]
  · rintro ⟨hz,hF⟩
    refine ⟨hz,?_⟩
    apply hInj (hRem hz) hq
    rw [hCompose]
    exact hF

/-- The complete actual marked strip supplies exactly all old-return
preimages of the shifted beta inside the true parent phase. -/
theorem marked_strip_full_relative_fiber {d n i:ℕ} (hd:2≤d) (hn:0<n) (hi:i<n)
    {c q:ℂ} (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀ k:ℕ,0<k→k<n→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hq:q∈criticalIter d c '' littleFill L)
    {A B H:ℝ} {W:Set ℂ}
    (M:MarkedStrip hd c (n-i) q A B H ((criticalIter d c)^[i+1] '' littleFill L) W) :
    range M.x={z|z∈((criticalIter d c)^[i+1] '' littleFill L)∧
      (criticalIter d c)^[n] z=(criticalIter d c)^[i] q}:=
  M.filled_fiber.trans (actual_value_phase_relative_fiber_eq hd hn hi L hU hVc hVb hVf hSkip h0 hq)

end GeneralMultibrot.ActualRawStripRelativeFiber
