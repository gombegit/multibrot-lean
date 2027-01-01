/- Fully physical small-denominator round capture, starting from the
actual finite-depth family, actual repelling deficit, and the literal
center seed. All inverse disks are constructed from actual punctures. -/
module
public import GeneralMultibrot.UnboundedActualCaptureBasic
public import GeneralMultibrot.UnboundedActualCaptureSmallChain
@[expose] public section
noncomputable section
open Set Metric Filter Topology Function Complex
open GeneralMultibrot.UnboundedActualCaptureBasic GeneralMultibrot.UnboundedActualCaptureSmallChain
open GeneralMultibrot.UnboundedActualRoundCaptureSteps GeneralMultibrot.UnboundedActualRoundCapture
open GeneralMultibrot.UnboundedActualRayCapture GeneralMultibrot.CriticalValueBlaschkeMotion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.RepellingAccessibility
namespace GeneralMultibrot.UnboundedActualCaptureSmallPhysical
set_option maxHeartbeats 1900000

theorem actual_round_family {d p k N:ℕ}{D T:Set ℂ}{Ψ Z B:ℂ → ℂ}
    (A:Basic d p k N D Ψ Z B)(hTD:T⊆D){v:ℝ}(hDef:∀μ∈T,
      ‖deriv (criticalIter d (Ψ μ))^[p*k] (B μ)‖⁻¹≤1-2*v):
    ∃r r':ℂ → ℝ,∃g:ℂ → ℂ → ℂ,
      (∀μ∈T,RoundAt d (Ψ μ) (B μ) (p*k) (p*k) (r μ) (g μ) v)∧
      ∀μ∈T,RoundAt d (Ψ μ) (B μ) (p*k) (N*(p*k)) (r' μ) (g μ) v:=by
  classical
  have hnN:p*k≤N*(p*k):=Nat.le_mul_of_pos_left _ (by have:=A.hN;omega)
  have hR:∀μ:ℂ,∃r r':ℝ,∃g:ℂ → ℂ,μ∈T → 
      RoundAt d (Ψ μ) (B μ) (p*k) (p*k) r g v∧RoundAt d (Ψ μ) (B μ) (p*k) (N*(p*k)) r' g v:=by
    intro μ
    by_cases hμ:μ∈T
    · have hP:PeriodicPointOfPeriod d (Ψ μ) (B μ) (p*k):=A.old_return (hTD hμ)
      have hAvoid:∀l:ℕ,1≤l → l≤N*(p*k) → criticalOrbit d (Ψ μ) l≠B μ:=fun l hl hln=>A.prefix_old_avoid (hTD hμ) hl hln
      obtain ⟨r,g,R⟩:=actual_exists_round_disk (by have:=A.hd;omega) A.hn le_rfl hP.2
        (fun l hl hln=>hAvoid l hl (hln.trans hnN)) (hDef μ hμ)
      obtain ⟨r',g',R'⟩:=actual_exists_round_disk (by have:=A.hd;omega) A.hn hnN hP.2 hAvoid (hDef μ hμ)
      have hrr:r'≤r:=by
        obtain ⟨j,hj,hjn,hEq⟩:=R.eq
        rw [hEq];exact R'.le j hj (hjn.trans hnN)
      exact ⟨r,r',g,fun _=>⟨R,R.mono R'.pos hrr hnN R'.le R'.eq⟩⟩
    · exact ⟨0,0,0,fun h=>False.elim (hμ h)⟩
  choose r r' g hrg using hR
  exact ⟨r,r',g,fun μ hμ=>(hrg μ hμ).1,fun μ hμ=>(hrg μ hμ).2⟩

/-- Actual small capture on every radial step; the only seed input is a
small round capture at the actual center, at the prescribed depth.
The radius ratio at the last anchor is constructed from the true
attracting basin family there and all positive critical marks. -/
theorem actual_small_capture_from_basic {d p k N count:ℕ}{D T:Set ℂ}{Ψ Z B:ℂ → ℂ}
    (A:Basic d p k N D Ψ Z B)(hTD:T⊆D)
    {φ:ℕ → ℂ → ℂ}{sEnd:ℕ → ℂ}
    (hφ:∀i,DifferentiableOn ℂ (φ i) (ball 0 1))(hφD:∀i,MapsTo (φ i) (ball 0 1) D)
    (hHalf:∀i,MapsTo (φ i) (ball 0 (1/2)) T)
    (hTime:∀i,sEnd i∈ball (0:ℂ) (1/2))(hLink:∀i,i<count → φ i (sEnd i)=φ (i+1) 0)(hZero:φ 0 0=0)
    {η:ℂ}(hη:‖η‖=1){ε v x E:ℝ}(hε:0<ε)(hε1:ε≤1/2)
    (hLast:φ count 0=((1-ε/16:ℝ):ℂ)*η)
    (hv0:0<v)(hv:v≤1/2)(hx0:0<x)(hx:x≤v/4)(hE1:1≤E)
    (hE:∀q:ℂ → ℂ,DifferentiableOn ℂ q (ball 0 1) → (∀s∈ball (0:ℂ) 1,q s≠0∧q s≠1) → 
      ∀a:ℝ,0<a → a≤1/3 → ‖q 0‖≤a^E → ∀s∈ball (0:ℂ) (1/2),‖q s‖<a)
    (hDef:∀μ∈T,‖deriv (criticalIter d (Ψ μ))^[p*k] (B μ)‖⁻¹≤1-2*v)
    (θ:Bool → ℝ)(hθ:∀σ,phaseAngle (θ σ)^(d^(p*k))=phaseAngle (θ σ)):
    ∃r r':ℂ → ℝ,∃g:ℂ → ℂ → ℂ,
      RoundAt d (Ψ 0) (B 0) (p*k) (p*k) (r 0) (g 0) v∧
      ∀j₀ J₀:ℕ,Captures (criticalIter d (Ψ 0))^[p*k] (p*k) (B 0) (fun σ t=>A.Y θ σ t 0)
        (ball (B 0) (x^E*r 0)) j₀ (g 0) → 
      J₀=j₀+count*⌈(E-1)*Real.log (1/x)/v⌉₊+⌈40*Real.log (1/ε)/v⌉₊ → J₀≤N  → 
      ∀s∈ball (0:ℂ) (1/2),
        (∀l:ℕ,1≤l → l≤N*(p*k) → criticalOrbit d (Ψ (φ count s)) l∉ball (B (φ count s)) (x*r' (φ count s)))∧
        Captures (criticalIter d (Ψ (φ count s)))^[p*k] (p*k) (B (φ count s))
          (fun σ t=>A.Y θ σ t (φ count s)) (ball (B (φ count s)) (x*r' (φ count s))) J₀ (g (φ count s)):=by
  obtain ⟨r,r',g,hR,hR'⟩:=actual_round_family A hTD hDef
  have h0:(0:ℂ)∈ball 0 (1/2):=mem_ball_self (by norm_num)
  have h0T:(0:ℂ)∈T:=hZero ▸ hHalf 0 h0
  let μ:=φ count 0
  have hμT:μ∈T:=hHalf count h0
  have hμD:μ∈D:=hTD hμT
  have hμN:‖μ‖<1:=by
    change ‖φ count 0‖<1
    rw [hLast,norm_mul,norm_real,Real.norm_of_nonneg (by linarith),hη,mul_one]
    linarith
  have hMM:‖cycleMultiplier d (Ψ μ) (Z μ) (p*k)‖<1:=by
    rw [(A.ZP μ hμD).2,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hμN (by have:=A.hd;omega)
  let H:=attractingPeriodLocus d (p*k)
  let s:H:=⟨Ψ μ,⟨Z μ,(A.ZP μ hμD).1,hMM⟩⟩
  obtain ⟨F⟩:=exists_family (d:=d) (p:=p*k) A.hd (H:=H) Subset.rfl
  have hFM:cycleMultiplier d (s:ℂ) (F.a s) (p*k)=(((1-ε/16:ℝ):ℂ)*η)^(d-1):=by
    calc _=cycleMultiplier d (Ψ μ) (Z μ) (p*k):=exact_attracting_multiplier_unique A.hd (F.a_spec s).2.1 (A.ZP μ hμD).1 (F.a_spec s).2.2 hMM
         _=μ^(d-1):=(A.ZP μ hμD).2
         _=_:=by dsimp [μ];rw [hLast]
  have hBM:1<‖cycleMultiplier d (Ψ μ) (B μ) (p*k)‖:=by
    have hDef':=hDef μ hμT
    rw [deriv_iterate_eq_cycleMultiplier] at hDef'
    have hP:cycleMultiplier d (Ψ μ) (B μ) (p*k)≠0:=by
      rw [cycleMultiplier_multiple (A.BP μ hμD).periodic k]
      -- The repelling defect alone rules out nonzero inverse equal
      -- zero only if the actual old cycle is noncritical.  Exact
      -- distinct attracting and old periods at this interior point
      -- exclude zero multiplier by attracting-cycle uniqueness.
      intro he
      have hOld:‖cycleMultiplier d (Ψ μ) (B μ) p‖<1:=by
        have hz:cycleMultiplier d (Ψ μ) (B μ) p=0:=by
          by_contra hn
          exact (pow_ne_zero k hn) he
        rw [hz,norm_zero];norm_num
      have hP:=exact_attracting_period_unique A.hd (A.BP μ hμD) (A.ZP μ hμD).1 hOld hMM
      nlinarith [A.hp,A.hk]
    have hPos:0<‖cycleMultiplier d (Ψ μ) (B μ) (p*k)‖:=norm_pos_iff.2 hP
    have hI:‖cycleMultiplier d (Ψ μ) (B μ) (p*k)‖⁻¹<1:=by linarith
    exact (inv_lt_one₀ hPos).1 hI
  have hBP':PeriodicPointOfPeriod d (Ψ μ) (B μ) (p*k):=A.old_return hμD
  have hNC:B μ∉interior (filledJuliaSet d (Ψ μ)):=(repelling_point_frontier A.hd A.hn hBP'.2 hBM).2
  have hnN:p*k≤N*(p*k):=Nat.le_mul_of_pos_left _ (by have:=A.hN;omega)
  have hRatio:ε^(40:ℝ)*r μ≤r' μ:=actual_small_radius_mark_ratio A.hd hnN F s hNC hη hε hε1 hFM (hR μ hμT) (hR' μ hμT)
  refine ⟨r,r',g,hR 0 h0T,?_⟩
  intro j₀ J₀ hSeed hJ hJN
  exact actual_small_capture_chain (c:=Ψ) (α:=B) (Y:=A.Y θ) (φ:=φ) (sEnd:=sEnd)
    (d:=d) (n:=p*k) (N:=N) (count:=count) (Ncrit:=N*(p*k)) (r:=r) (r':=r') (g:=g) (by have:=A.hd;omega) hnN hTime hLink hZero hv0 hv hx0 hx hE1 hε (by linarith) (Cm:=40) (by norm_num) hE
    (fun i=>A.ΨA.differentiableOn.comp (hφ i) (hφD i))
    (fun i=>A.BA.differentiableOn.comp (hφ i) (hφD i))
    (fun i s hs=>(A.old_return (hφD i hs)).2)
    (fun i σ t ht=>(A.y_diff θ σ ht.2).comp (hφ i) (hφD i))
    (fun i s hs=>A.rayAt θ hθ (hφD i hs))
    (fun i s hs σ t ht=>A.y_ne_α θ (hφD i hs) ht.2)
    (fun i s hs σ t ht l hl hln=>A.y_ne_prefix θ (hφD i hs) ht.2 hln)
    (fun i s hs l hl hln=>A.prefix_old_avoid (hφD i hs) hl (hln.trans hnN))
    (fun s hs l hl hln=>A.prefix_old_avoid (hφD count hs) hl hln)
    (fun i s hs=>hR _ (hHalf i hs)) (fun s hs=>hR' _ (hHalf count hs))
    hRatio hSeed hJ hJN

end GeneralMultibrot.UnboundedActualCaptureSmallPhysical
