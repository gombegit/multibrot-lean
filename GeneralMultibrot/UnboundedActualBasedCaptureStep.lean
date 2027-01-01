/- Actual large-denominator capture transport over a holomorphic time
step. The same physical motion transports the whole path witnessing
branch selection, so no continuity of arbitrary chosen inverse charts
in the parameter is assumed. -/
module
public import GeneralMultibrot.UnboundedActualBasedCaptureDomain
public import GeneralMultibrot.UnboundedActualCapturePersist
public import GeneralMultibrot.UnboundedActualRoundCaptureSteps
public import GeneralMultibrot.ActualHolomorphicMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualBasedCaptureDomain GeneralMultibrot.UnboundedActualCapturePersist
open GeneralMultibrot.UnboundedActualRoundCaptureSteps GeneralMultibrot.UnboundedActualRayCapture
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.Slod
namespace GeneralMultibrot.UnboundedActualBasedCaptureStep
set_option maxHeartbeats 1500000

/-- Moving the genuine finite-depth sides inside the actual buffered
physical disks propagates a capture, including the exact choice of the
return inverse. This is the physical version of source `step_large`. -/
theorem actual_based_capture_step {d n k N j:ℕ}(hd:0<d)(hk:0<k)(hj:j≤N)
    {c α:ℂ→ℂ}{Y:Bool→ℝ→ℂ→ℂ}{P I:ℂ→ℂ→ℂ}{a₀ a a' q:ℝ}
    (ha₀:0≤a₀)(ha:a₀≤a)(haa':a≤a')(hak:a'<k)(hq0:0≤q)(hq1:q<1)
    (hc:ContinuousOn c (ball 0 (1/2)))(hα:ContinuousOn α (ball 0 (1/2)))
    (hαF:∀s∈ball (0:ℂ) (1/2),(criticalIter d (c s))^[n] (α s)=α s)
    (hD:∀s∈ball (0:ℂ) (1/2),DiskAt d n k (c s) (α s) (P s) (I s) a₀ q)
    (hY:∀σ t,t∈Icc (0:ℝ) ((N+2)*n:ℕ)→ContinuousOn (Y σ t) (ball 0 (1/2)))
    (hR:∀s∈ball (0:ℂ) (1/2),RaysAt d (c s) n (fun σ t=>Y σ t s) ((N+2)*n:ℕ))
    (M:Motion)(hMα:∀s∈ball (0:ℂ) (1/2),M.H s (α 0)=α s)
    (hMY:∀s∈ball (0:ℂ) (1/2),∀σ t,t∈Icc (0:ℝ) ((N+2)*n:ℕ)→M.H s (Y σ t 0)=Y σ t s)
    (hImage:∀s∈ball (0:ℂ) (1/2),MapsTo (M.H s) (P 0 '' Dk k a') (P s '' Dk k a))
    (hCap:Captures (criticalIter d (c 0))^[n] n (α 0) (fun σ t=>Y σ t 0)
      (P 0 '' Dk k a') j (gOf k (P 0) (I 0) a₀)):
    ∀s∈ball (0:ℂ) (1/2), Captures (criticalIter d (c s))^[n] n (α s) (fun σ t=>Y σ t s)
      (P s '' Dk k a) j (gOf k (P s) (I s) a₀):=by
  let S:=ball (0:ℂ) (1/2)
  let U:=fun s=>P s '' Dk k a
  let G:=fun s=>gOf k (P s) (I s) a₀
  have h0:(0:ℂ)∈S:=mem_ball_self (by norm_num)
  have hsD:S⊆ball (0:ℂ) 1:=ball_subset_ball (by norm_num)
  have hak':a<k:=lt_of_le_of_lt haa' hak
  have hDom:=fun s hs=>(hD s hs).domain hk hq0 hq1 ha₀ ha hak'
  have hjD:∀t∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ),t∈Icc (0:ℝ) ((N+2)*n:ℕ):=by
    intro t ht
    refine ⟨(Nat.cast_nonneg _).trans ht.1,ht.2.trans ?_⟩
    exact_mod_cast Nat.mul_le_mul_right n (by omega:j+2≤N+2)
  have hArcs:∀s∈S,∀σ t,t∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ)→Y σ t s∈U s:=by
    intro s hs σ t ht
    rw [←hMY s hs σ t (hjD t ht)]
    exact hImage s hs (hCap.arcs σ t ht)
  intro s hs
  refine ⟨(hDom s hs).1,(hDom s hs).2.1,(hDom s hs).2.2.1,(hDom s hs).2.2.2.1,(hDom s hs).2.2.2.2.1,
    (hDom s hs).2.2.2.2.2,hArcs s hs,?_⟩
  intro σ t ht
  have ht':t∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ):=⟨ht.1,ht.2.trans (by exact_mod_cast Nat.mul_le_mul_right n (by omega:j+1≤j+2))⟩
  have htn:t+n∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ):=by push_cast at ht ⊢;constructor <;> nlinarith [ht.1,ht.2,Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨u,hu,huY⟩:=hCap.arcs σ t ht'
  let Γ:ℂ×ℝ→ℂ:=fun v=>M.H v.1 (P 0 ((clamp v.2:ℂ)*u))
  have hRad:∀b:ℝ,(clamp b:ℂ)*u∈Dk k a':=by
    intro b
    unfold Dk at hu ⊢
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_mul,norm_real,Real.norm_of_nonneg (clamp_mem b).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (clamp_mem b).2).trans_lt hu
  have hΓ:ContinuousOn Γ (S×ˢ (univ:Set ℝ)):=by
    have hF:Continuous (fun v:ℂ×ℝ=>(clamp v.2:ℂ)*u):=by fun_prop
    have hP:ContinuousOn (fun v:ℂ×ℝ=>P 0 ((clamp v.2:ℂ)*u)) (S×ˢ (univ:Set ℝ)):=
      (hD 0 h0).diff.continuousOn.comp hF.continuousOn (fun v hv=>DiskAt.sub1 ha₀ (ha.trans haa') (hRad v.2))
    exact M.cont.comp (continuousOn_fst.prodMk hP) (fun v hv=>⟨hsD hv.1,mem_univ _⟩)
  have hΓU:∀s∈S,∀b,Γ (s,b)∈U s:=fun s hs b=>hImage s hs ⟨_,hRad b,rfl⟩
  have hΓ0:∀s∈S,Γ (s,0)=α s:=by
    intro s hs;unfold Γ;simp only [clamp_zero,ofReal_zero,zero_mul];rw [(hD 0 h0).zero,hMα s hs]
  have hΓ1:∀s∈S,Γ (s,1)=Y σ t s:=by
    intro s hs;unfold Γ;simp only [clamp_one,ofReal_one,one_mul];rw [huY,hMY s hs σ t (hjD t ht')]
  have hav:∀s∈S,∀v∈U s,v∉criticalValueSet d (c s) n:=by
    intro s hs v hv
    obtain ⟨u,hu,rfl⟩:=hv
    exact not_mem_criticalValueSet_iff.2 (fun i hi hin=>(hD s hs).avoid _ (DiskAt.sub ha hu) i hi hin)
  exact actual_persistent_capture_equation hd isOpen_ball (convex_ball _ _) h0 hc hα hαF
    (fun s hs=>(hDom s hs).2.1) (fun s hs=>(hDom s hs).2.2.2.1) (fun s hs=>(hDom s hs).2.2.2.2.1) hav
    (hY σ (t+n) (hjD (t+n) htn)) (fun s hs=>(hR s hs).back σ t (hjD t ht').1 (hjD _ htn).2)
    hΓ hΓU hΓ0 hΓ1 (hCap.eqn σ t ht) s hs

/-- If the inverse radial inclusion carries the terminal captured
image back into a source region missing all named prefix marks, the
terminal captured image misses them too. -/
theorem actual_based_step_marks {d k M:ℕ}{c:ℂ→ℂ}{P:ℂ→ℂ→ℂ}{a b:ℝ}(H:Motion){s:ℂ}
    (hMarks:∀j:ℕ,1≤j→j≤M→H.H s (criticalOrbit d (c 0) j)=criticalOrbit d (c s) j)
    (hBack:MapsTo (H.H s).symm (P s '' Dk k b) (P 0 '' Dk k a))
    (hAvoid:∀j:ℕ,1≤j→j≤M→criticalOrbit d (c 0) j∉P 0 '' Dk k a):
    ∀j:ℕ,1≤j→j≤M→criticalOrbit d (c s) j∉P s '' Dk k b:=by
  intro j hj hjM h
  have hh:=hBack h
  rw [←hMarks j hj hjM,Homeomorph.symm_apply_apply] at hh
  exact hAvoid j hj hjM hh

end GeneralMultibrot.UnboundedActualBasedCaptureStep
