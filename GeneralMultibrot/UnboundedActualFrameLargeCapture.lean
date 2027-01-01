/- Final physical large-capture glue for the exact same marked Frame
and center ray pair. Uniform scalar conditions are explicit; the
whole family of actual scales and capture maps is constructed. -/
module
public import GeneralMultibrot.UnboundedActualLargeRadialCapture
public import GeneralMultibrot.UnboundedMovingFilledCapScale
public import GeneralMultibrot.ActualContainLargeSeedAnyInverse
public import GeneralMultibrot.UnboundedMovingCenterStart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualLargeRadialCapture GeneralMultibrot.UnboundedMovingFilledCapScale
open GeneralMultibrot.UnboundedActualCaptureBasic GeneralMultibrot.UnboundedMovingScaleChain
open GeneralMultibrot.UnboundedMovingGoodMark GeneralMultibrot.UnboundedMovingNavigation GeneralMultibrot.UnboundedMovingActualMoved
open GeneralMultibrot.UnboundedMovingActualPi GeneralMultibrot.UnboundedActualBasedCaptureDomain GeneralMultibrot.UnboundedActualRayCapture
open GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.UnboundedMovingCenterStart GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.ActualContainCenterCaptureSeed
open GeneralMultibrot.UnboundedActualMotionBoundaryProfile GeneralMultibrot.ActualContainRadialSteps GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.UnboundedActualFrameLargeCapture
set_option maxHeartbeats 2500000
variable [Deg:CuspDegree]

theorem actual_uniform_frame_large_capture {Cξ e a Acenter:ℝ}(hCξ:1≤Cξ)(he:0<e)(ha:0<a)(ha1:a≤1/4)(hae:a≤e/2)(hAcenter:1≤Acenter):
    ∃rs B₀ K:ℝ,∃m CE:ℕ,0<rs∧rs≤1/2∧1≤B₀∧32≤K∧1≤m∧1≤CE∧
    ∀CE':ℕ,CE≤CE' → 
    ∀{C:ℝ}{Q n:ℕ}{c:ℂ}(P:ActualNFProfile C Q n c)
    {η:ℂ}(hη:‖η‖=1){δ ε ρ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(hηδ:δ≤‖η-1‖)
    (hε:0<ε)(hε1:ε≤1/2)(hεa:ε≤a*δ^2)(hρ:0<ρ)(hρrs:ρ≤rs/4)
    {N:ℕ}{Ψ B Z:ℂ → ℂ}(A:Basic Deg.d P.F.nm P.F.k N (ball (0:ℂ) 1∪ball η ε) Ψ Z B)
    (hΨ:AnalyticOnNhd ℂ Ψ (ball 0 (1+e)))(hB:AnalyticOnNhd ℂ B (ball 0 (1+e)))
    (hBP:∀μ∈ball (0:ℂ) (1+e),ExactPeriodicPoint Deg.d (Ψ μ) (B μ) P.F.nm)
    (hΨ0:Ψ 0=c)(hAlign:∀i,contactLabels Deg.d P.F.nm c (B 0) i=P.F.P (i+1) 0)
    (hAtOne:∀x∈Om 1 e,x^(Deg.d-1)=1 → ∀z,PeriodicPointOfPeriod Deg.d (Ψ x) z (P.F.nm*P.F.k) → 
      cycleMultiplier Deg.d (Ψ x) z (P.F.nm*P.F.k)=1 → GoodMark Deg.d (P.F.nm*P.F.k) Ψ x z)
    (hMap:ball η ε⊆Om 1 e)
    (hLift:∀φ:ℂ → ℂ,AnalyticOnNhd ℂ φ (ball 0 1) → MapsTo φ (ball 0 1) (Om 1 e) → 
      ∀z,GoodMark Deg.d (P.F.nm*P.F.k) Ψ (φ 0) z → ∃Y:ℂ → ℂ,AnalyticOnNhd ℂ Y (ball 0 1)∧Y 0=z∧
        ∀t∈ball (0:ℂ) 1,GoodMark Deg.d (P.F.nm*P.F.k) Ψ (φ t) (Y t))
    (hNo:∀w∈ball (0:ℂ) (1+e),w≠0 → InjOn (fun l:ℕ=>criticalOrbit Deg.d (Ψ w) l) (Iic (2*(P.F.nm*P.F.k))))
    (ζ:ℂ)(hζ:IsPrimitiveRoot ζ P.F.k)
    (hOld:∀w∈ball (0:ℂ) (1+e),‖(cycleMultiplier Deg.d (Ψ w) (B w) P.F.nm)⁻¹-ζ‖≤Cξ/P.F.k^2)
    (hDef:∀w∈Pi 1 a η δ,a*δ^2/P.F.k≤1-(‖cycleMultiplier Deg.d (Ψ w) (B w) P.F.nm‖^P.F.k)⁻¹)
    (hBase:ScaleAt Deg.d P.F.k P.F.nm c (cycleSet Deg.d (P.F.nm*P.F.k) c 0) (contactLabels Deg.d P.F.nm c (B 0)) Acenter)
    {L Bδ C₁₇ α β aL:ℝ},1≤L → Real.log (10*P.F.k)≤L → 0≤C₁₇ → 2≤Bδ → 1/δ≤Bδ → Real.log (1/δ)≤L → 
    Real.exp (Real.sqrt L)≤Bδ → B₀*Acenter*L≤Bδ → K≤Bδ → Bδ^(m+1)≤(P.F.k:ℝ) → Bδ^CE'≤(P.F.k:ℝ) → 
    Bδ^CE'≤aL → 200000000*Bδ^m≤aL → (448*Real.log (16/ε))^2≤aL → 
    2*(Bδ*Bδ^CE')^CE'<(P.F.k:ℝ) → 2*(Bδ*(Bδ*aL)^CE')^CE'<(P.F.k:ℝ) → 
    (∀σ,phaseAngle (pairAngle α β σ)^(Deg.d^P.F.n)=phaseAngle (pairAngle α β σ)) → 
    ∀V:Bool → ℝ → ℂ,CenterRaySeed P α β L C₁₇ V → 
    (∀M:ℕ,(M:ℝ)≤1+8/ρ*Real.log (16/ε) → 
      ⌈2*L^2+C₁₇*Real.sqrt L+C₁₇*(Bδ*Bδ^CE')^CE'⌉₊
        +(M+1)*⌈4*(Bδ*Bδ^CE')^CE'/(a*δ^2)⌉₊+⌈4*(Bδ*(Bδ*aL)^CE')^CE'/(a*δ^2)⌉₊≤N) → 
    ∃J:ℕ,J≤N∧∃U:ℂ → Set ℂ,∃g:ℂ → ℂ → ℂ,
      ∀μ∈last η ε '' ball (0:ℂ) 1,
        (∀l:ℕ,1≤l → l≤N*(P.F.nm*P.F.k) → criticalOrbit Deg.d (Ψ μ) l∉U μ)∧
        Captures (criticalIter Deg.d (Ψ μ))^[P.F.nm*P.F.k] (P.F.nm*P.F.k) (B μ)
          (fun σ t=>A.Y (pairAngle α β) σ t μ) (U μ) J (g μ):=by
  obtain ⟨Amin,C',m₀,hAmin,hC',hSc⟩:=actual_uniform_filled_cap_scales Deg.hd hCξ he hAcenter
  let m:=m₀+1
  obtain ⟨rs,B₀,K,CE,hrs,hrs1,hB₀,hK,hCE,hCapture⟩:=actual_uniform_large_radial_capture hCξ ha m
  refine ⟨rs,B₀,K,m,CE,hrs,hrs1,hB₀,hK,by dsimp [m];omega,hCE,?_⟩
  intro CE' hCE' C Q n c P η hη δ ε ρ hδ hδ1 hηδ hε hε1 hεa hρ hρrs N Ψ B Z A hΨ hB hBP hΨ0 hAlign hAtOne hMap hLift hNo ζ hζ hOld hDef hBase L Bδ C₁₇ α β aL hL hlog hC17 hBδ hδB hδL hBexp hBaseB hKB hkBudget hkCE haL hAL hLog hkBig hkLarge hθ V seed hBound
  let p:=P.F.nm
  let k:=P.F.k
  have hk2:(2:ℝ)≤k:=by exact_mod_cast P.F.two_le
  let D:=ball (0:ℂ) 1∪ball η ε
  let T:=Pi 1 a η δ∩D
  have hN:P.F.n=p*k:=Nat.mul_comm _ _
  have hC:IsCenter Deg.d c (p*k):=hN ▸ P.hc
  have hBbase:ScaleAt Deg.d k p (Ψ 0) (cycleSet Deg.d (p*k) (Ψ 0) 0) (contactLabels Deg.d p (Ψ 0) (B 0)) Acenter:=by rw [hΨ0];exact hBase
  have hBk:Real.exp (Real.sqrt L)^m₀≤(k:ℝ):=
    (pow_le_pow_left₀ (by positivity) hBexp _).trans ((pow_le_pow_right₀ (by linarith) (by unfold m;omega)).trans hkBudget)
  have hRegion:∀μ∈T,∃A₀:ℝ,Amin≤A₀∧C'*(L*A₀)≤Real.exp (Real.sqrt L)^m₀∧
      ScaleAt Deg.d k p (Ψ μ) (cycleSet Deg.d (p*k) (Ψ μ) (Z μ)) (contactLabels Deg.d p (Ψ μ) (B μ)) A₀:=by
    intro μ hμ
    have hSep:∀u:ℂ,u^1=1 → δ≤‖η-u‖:=fun u hu=>by rw [pow_one] at hu;rw [hu];exact hηδ
    have hb:=Pi_bounds hη ha ha1 hae he hδ hδ1 hSep hμ.1
    exact hSc P.F.nm_pos P.F.two_le hη hε (by linarith) hΨ hB hBP A.ZA A.Z0 A.ZP hAtOne hMap hLift hNo ζ hζ hOld hBbase
      L δ hL hlog hδ hδL hBk μ hμ.2 hb.1.le (hb.2 1 (one_pow _))
  have hBudget:∀μ∈T,∃A₀:ℝ,1≤A₀∧L*A₀≤Bδ^m∧K*(L*A₀)≤k∧
      ScaleAt Deg.d k p (Ψ μ) (cycleSet Deg.d (p*k) (Ψ μ) (Z μ)) (contactLabels Deg.d p (Ψ μ) (B μ)) A₀:=by
    intro μ hμ
    obtain ⟨A₀,hA₀,hB,hS⟩:=hRegion μ hμ
    have hA₀1:1≤A₀:=hAmin.trans hA₀
    have hLA:0≤L*A₀:=by positivity
    have hBud:L*A₀≤Bδ^m:=calc
      _≤C'*(L*A₀):=le_mul_of_one_le_left hLA (by linarith)
      _≤_:=hB.trans ((pow_le_pow_left₀ (by positivity) hBexp _).trans (pow_le_pow_right₀ (by linarith) (by unfold m;omega)))
    refine ⟨A₀,hAmin.trans hA₀,hBud,?_ ,hS⟩
    calc K*(L*A₀)≤Bδ*Bδ^m:=mul_le_mul hKB hBud hLA (by linarith)
         _=Bδ^(m+1):=by rw [pow_succ];ring
         _≤k:=hkBudget
  have hInit:∃a₀:ℝ,1≤a₀∧L*a₀≤Bδ^m∧K*(L*a₀)≤k∧
      ScaleAt Deg.d k p (Ψ 0) (cycleSet Deg.d (p*k) (Ψ 0) (Z 0)) (contactLabels Deg.d p (Ψ 0) (B 0)) (a₀/B₀):=by
    let a₀:=B₀*Acenter
    have ha₀:1≤a₀:=by unfold a₀;nlinarith
    have hBud:L*a₀≤Bδ^m:=(show L*a₀≤Bδ from by unfold a₀;nlinarith).trans (by
      calc Bδ=Bδ^1:=by rw [pow_one]
           _≤_:=pow_le_pow_right₀ (by linarith) (by unfold m;omega))
    refine ⟨a₀,ha₀,hBud,?_ ,?_⟩
    · calc _≤Bδ*Bδ^m:=mul_le_mul hKB hBud (by positivity) (by linarith)
           _=Bδ^(m+1):=by rw [pow_succ];ring
           _≤k:=hkBudget
    · have heq:a₀/B₀=Acenter:=by unfold a₀;field_simp
      rw [heq,A.Z0];exact hBbase
  let μs:ℂ:=((1-ε/16:ℝ):ℂ)*η
  have hμsI:μs∈ball (0:ℂ) 1:=by dsimp [μs];rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg (by linarith),hη,mul_one];linarith
  have hμsT:μs∈T:=⟨radial_mem (m:=1) (by norm_num) hη hδ hδ1
    (fun u hu=>by rw [pow_one] at hu;rw [hu];exact hηδ) (by linarith:0≤1-ε/16) (by linarith),Or.inl hμsI⟩
  obtain ⟨A₀,hA₀,hAB,hAK,hS⟩:=hBudget μs hμsT
  have hA₀k:A₀/(k:ℝ)≤1/32:=by
    rw [div_le_iff₀ (show (0:ℝ)<k from P.F.k_pos)]
    have h1:A₀≤L*A₀:=le_mul_of_one_le_left (by linarith) hL
    have h2:32*A₀≤K*(L*A₀):=mul_le_mul hK h1 (by linarith) (by linarith)
    linarith
  have hAL':200000000*A₀≤aL:=by
    have h1:A₀≤L*A₀:=le_mul_of_one_le_left (by linarith) hL
    exact (mul_le_mul_of_nonneg_left (h1.trans hAB) (by norm_num)).trans hAL
  have hALdata:∃A₀:ℝ,0<A₀∧A₀/(k:ℝ)≤1/32∧200000000*A₀≤aL∧(448*Real.log (16/ε))^2≤aL∧
    ScaleAt Deg.d k p (Ψ μs) (cycleSet Deg.d (p*k) (Ψ μs) (Z μs)) (contactLabels Deg.d p (Ψ μs) (B μs)) A₀:=
    ⟨A₀,by linarith,hA₀k,hAL',hLog,hS⟩
  let Pbase:ℤ → ℂ → ℂ:=fun i=>P.F.P (i+1)
  have hPer:∀i,Pbase (i+p)=Pbase i:=by intro i;unfold Pbase p;rw [show i+(P.F.nm:ℤ)+1=i+1+P.F.nm by ring,P.F.P_per]
  have hPbase:∀i,Based (cycleSet Deg.d (p*k) (Ψ 0) (Z 0))ᶜ (contactLabels Deg.d p (Ψ 0) (B 0) i) (Pbase i):=by
    intro i
    rw [A.Z0,hΨ0,cycleSet_centerMarks hC,←P.hS,hAlign]
    exact ⟨P.F.P_univ (i+1),rfl⟩
  have hBzero:B 0=P.G.H 1 1:=by
    have hh:=hAlign 0
    have hn:1<P.F.n:=P.F.n_two
    have hIdx:idx P.F.n 1=1:=by rw [idx,Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hn)];norm_num
    have hg: P.F.P 1 0=P.G.H 1 1:=by
      have h:=(P.hT 1).A_eq 0 wire_zero
      rw [(P.hT 1).A_zero,neg_zero,Complex.exp_zero,hIdx] at h
      exact h
    simpa [contactLabels,idx,orbitPoint] using hh.trans hg
  let j₀:=⌈2*L^2+C₁₇*Real.sqrt L+C₁₇*(Bδ*Bδ^CE')^CE'⌉₊
  have hSeed:∀I:ℂ → ℂ,DiskAt Deg.d (p*k) k (Ψ 0) (B 0) (Pbase 0) I (Bδ^CE') (1-a*δ^2/(2*k)) → 
      Captures (criticalIter Deg.d (Ψ 0))^[p*k] (p*k) (B 0) (fun σ t=>A.Y (pairAngle α β) σ t 0)
        (Pbase 0 '' Dk k ((Bδ*Bδ^CE')^CE')) j₀ (gOf k (Pbase 0) I (Bδ^CE')):=by
    intro I hI
    have hI':DiskAt Deg.d P.F.n P.F.k c (P.G.H 1 1) (P.F.P 1) I (Bδ^CE') (1-a*δ^2/(2*(P.F.k:ℝ))):=by
      simpa only [p,k,Pbase,zero_add,←hN,hΨ0,hBzero] using hI
    have hu0:Bδ^CE'≤(Bδ*Bδ^CE')^CE':=by
      have h1:1≤Bδ^CE':=one_le_pow₀ (by linarith)
      have h2:1≤Bδ*Bδ^CE':=by nlinarith
      calc _≤Bδ*Bδ^CE':=le_mul_of_one_le_left (by positivity) (by linarith)
           _≤_:=by simpa only [pow_one] using (pow_le_pow_right₀ h2 (show 1≤CE' from hCE.trans hCE'))
    have hu1:1≤(Bδ*Bδ^CE')^CE':=(one_le_pow₀ (by linarith : 1≤Bδ)).trans hu0
    have hkpos:0<(k:ℝ):=P.F.k_pos
    have hq0:0≤1-a*δ^2/(2*(k:ℝ)):=by
      have hh:a*δ^2/(2*(k:ℝ))≤1:=by
        rw [div_le_iff₀ (by positivity)]
        have hδ2:δ^2≤1:=by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hδ2 ha.le,P.F.k_pos]
      linarith
    have hq1:1-a*δ^2/(2*(k:ℝ))<1:=by
      have hh:0<a*δ^2/(2*(k:ℝ)):=by positivity
      linarith
    have hj:(P.F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L+C₁₇*(Bδ*Bδ^CE')^CE')≤(j₀*P.F.n:ℕ):=by
      have hh:(P.F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L+C₁₇*(Bδ*Bδ^CE')^CE')≤(j₀:ℝ)*(P.F.n:ℝ):=by
        rw [mul_comm (j₀:ℝ)]
        exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
      simpa only [Nat.cast_mul] using hh
    have hCpt:=actual_center_large_seed_any_inverse P seed hI' (by positivity) hq0 hq1 hu0 hu1 (by linarith) hj
    simpa only [Basic.Y,p,k,Pbase,zero_add,←hN,hΨ0,hBzero] using hCpt
  have hkpos:0<(k:ℝ):=P.F.k_pos
  have hy:a*δ^2/(2*(k:ℝ))≤1:=by
    rw [div_le_iff₀ (by positivity)]
    have hδ2:δ^2≤1:=by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hδ2 ha.le,P.F.k_pos]
  have hOldT:∀μ∈T,‖(cycleMultiplier Deg.d (Ψ μ) (B μ) p)⁻¹-ζ‖≤Cξ/k^2:=by
    intro μ hμ
    have hsep:∀u:ℂ,u^1=1 → δ≤‖η-u‖:=fun u hu=>by rw [pow_one] at hu;rw [hu];exact hηδ
    have hh:=(Pi_bounds hη ha ha1 hae he hδ hδ1 hsep hμ.1).1
    exact hOld μ (mem_ball_zero_iff.2 (by linarith))
  exact hCapture CE' hCE' A hη hδ hδ1 hηδ hε hε1 hεa hρ hρrs subset_rfl
    L Bδ hL hlog hBδ hδB hkCE hy ζ hζ hOldT
    (fun μ hμ=>hDef μ hμ.1) hInit hBudget Pbase hPer hPbase aL haL hkBig hkLarge hALdata
    (pairAngle α β) (by intro σ;rw [←hN];exact hθ σ) hSeed hBound

end GeneralMultibrot.UnboundedActualFrameLargeCapture
