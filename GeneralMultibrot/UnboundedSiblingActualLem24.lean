/- Physical §2.4 sibling chart and center, with the same true multiplier
coordinate as the actual parent Full. -/
module
public import GeneralMultibrot.UnboundedSiblingCoordinateTransport
public import GeneralMultibrot.UnboundedSiblingPhysicalChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open ParamRays (Full coord)
open UnboundedNearRoot.Cyc (diskRad sJ)
open SibP (Tq)
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false

theorem actual_sibling_lem24 (RT:ℝ):
    ∃ ε η K B:ℝ,0<ε∧0<η∧0<K∧0<B∧
      ∀ (X:Full C Λ) (p q k:ℕ),2≤q→2≤k→K<(k:ℝ)→
      ∀ (cPar cSibling:ℂ),
      cPar∈attractingPeriodLocus Deg.d (p*q)→cSibling∈attractingPeriodLocus Deg.d (p*q*k)→
      ∀ (APar:HyperbolicMultiplierChart Deg.d (p*q) cPar)
        (ASib:HyperbolicMultiplierChart Deg.d (p*q*k) cSibling)
        (FPar FSib:ℂ→ℂ),
      ContinuousOn FPar (closedBall (0:ℂ) 1)→EqOn FPar APar.ψ (ball 0 1)→
      ContinuousOn FSib (closedBall (0:ℂ) 1)→EqOn FSib ASib.ψ (ball 0 1)→
      (∀ J:ℝ,0<J→(sJ J).re<Λ→X.Y.ψ (Real.exp (-1/J))=APar.ψ (diskRad J))→
      ∀ z:ℂ,ExactPeriodicPoint Deg.d (FPar 1) z p→
      IsPrimitiveRoot (cycleMultiplier Deg.d (FPar 1) z p) q→
      ∀ ζ:ℂ,ζ=Complex.exp (2*(Real.pi:ℂ)*Complex.I/(((Deg.d-1:ℕ):ℂ)*(k:ℂ)))→
      ‖ζ‖=1→IsPrimitiveRoot (ζ^(Deg.d-1)) k→FSib 1=FPar ζ→
      ∃ ψS:ℂ→ℂ,AnalyticOnNhd ℂ ψS (ball 1 η)∧
          ψS 0=ASib.ψ 0∧ψS 1=FSib 1∧
          (∀ μ∈ball (1:ℂ) η,μ≠1→∃ z':ℂ,ExactPeriodicPoint Deg.d (ψS μ) z' (p*q*k)∧
            cycleMultiplier Deg.d (ψS μ) z' (p*q*k)=μ)∧
          (∀ ν:ℂ,‖ν‖<1+ε→∃ T:ℂ,RT<‖T‖∧ψS ν=coord X.Y.ψ T∧‖T-(k:ℂ)‖≤B)∧
          (∃ v τ:ℂ,Tq k v τ∧‖τ‖≤B∧ASib.ψ 0=X.Y.ψ (exp v))∧
          (∃ s:ℝ,0<s∧EqOn (fun w:ℂ=>ψS (w^(Deg.d-1))) ASib.ψ (ball 1 s∩ball 0 1)) := by
  obtain ⟨ε,η,A,hε,hη,hηh,hA,hChart⟩:=actual_physical_sibling_chart Deg.hd
  obtain ⟨K₀,B,R,hK₀,hB,hR,hT⟩:=
    UnboundedSiblingExtendedT.actual_sibling_extended_T_localization Deg.hd
      (UnboundedA2.actual_uniform_annular_noncriticality Deg.hd) hA.le (Real.exp_pos Λ)
  let K:=max K₀ (RT+B)
  have hK:0<K:=hK₀.trans_le (le_max_left _ _)
  refine ⟨ε,η,K,B,hε,hη,hK,hB,?_⟩
  intro X p q k hq hk hkK cPar cSib hcPar hcSib APar ASib FPar FSib hFPar hEqPar hFSib hEqSib hRad z hz hPrim ζ hζeq hζ hζprim hAttach
  -- The actual tracked point is at the specified sibling root, not a
  -- separately postulated multiplier germ.
  have hneq:ζ^(Deg.d-1)≠1:=by
    intro h
    have hdiv:=hζprim.dvd_of_pow_eq_one 1 (by rw [h,one_pow])
    exact (by omega:¬ k≤1) (Nat.le_of_dvd one_pos hdiv)
  obtain ⟨zS,hzS,hMult,_⟩:=UnboundedParameterChart.boundary_tracked_nonparabolic_point Deg.hd hcPar APar hFPar hEqPar hζ hneq
  have hzS':ExactPeriodicPoint Deg.d (FSib 1) zS (p*q):=hAttach.symm ▸ hzS
  have hPrimS:IsPrimitiveRoot (cycleMultiplier Deg.d (FSib 1) zS (p*q)) k:=by rw [hAttach,hMult];exact hζprim
  obtain ⟨ψS,hψS,hψ0,hψ1,hψB,hψMark,hψPower⟩:=hChart (p*q) k hk (FSib 1) zS hzS' hPrimS cSib hcSib ASib FSib hFSib hEqSib rfl
  obtain ⟨P,hP,hP1,hPower,hLoc⟩:=hT p q k hq hk ((le_max_left _ _).trans_lt hkK)
    cPar cSib hcPar hcSib APar ASib FPar FSib hFPar hEqPar hFSib hEqSib z hz hPrim ζ hζeq hζ hζprim hAttach
  have hm:0<((Deg.d-1:ℕ):ℝ):=Nat.cast_pos.2 (by have:=Deg.hd;omega)
  have hs:0<min (1/2:ℝ) (R/(((Deg.d-1:ℕ):ℝ)*2^(Deg.d-1))):=lt_min (by norm_num) (div_pos hR (by positivity))
  have hEq:=root_branch_agreement_of_radial X hR hs hP hPower hRad
  refine ⟨ψS,hψS,hψ0,hψ1,hψMark,?_,?_,hψPower⟩
  · intro ν hν
    obtain ⟨μ,hμ,hLoc',hlog,hT'⟩:=hLoc (ψS ν) (Or.inr (hψB ν (mem_ball_zero_iff.2 hν)))
    exact reciprocal_of_localization hEq hμ hLoc' hlog hT' ((le_max_right _ _).trans_lt hkK)
  · have hν:‖(0:ℂ)‖<1+ε:=by simp;linarith
    have hB0:=hψB 0 (mem_ball_zero_iff.2 hν)
    rw [hψ0] at hB0
    obtain ⟨μ,hμ,hLoc',hlog,hT'⟩:=hLoc (ASib.ψ 0) (Or.inr hB0)
    exact center_log_of_localization hEq hμ hLoc' hlog hT'

end GeneralMultibrot.ActualSibling21
