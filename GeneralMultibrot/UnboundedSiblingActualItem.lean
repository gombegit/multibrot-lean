/- All parameter-side fields of §21 at one actual positive sibling.
Uniform constants chosen once over the entire physical Entry class. -/
module
public import GeneralMultibrot.UnboundedPhysicalExteriorUnique
public import GeneralMultibrot.UnboundedPhysicalClassSelector
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot.Cyc (Sat Disks Entry diskRad sJ)
open ParamRays (Full Par Wk Lem2 coord rayPt)
open ActualSibling19 (Sb)
open SatelliteChains (UU)
open ActualParamRayExterior ActualDynamicalBoettcher ParameterRaysCore
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 3000000

theorem actual_item_uniform (E:ExteriorData Deg.d)(hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    (hC:0<C){𝓒:Set (Sat C Λ)}(D:∀ Z∈𝓒,Disks Z)(hEntry:Entry 𝓒)
    {Φ:ℂ→ℂ}(hExt:ExtMap Deg.hd Φ)
    {C₂ C₀ RT₀:ℝ}(hC₂:1≤C₂)(hC₀:0<C₀)(hRT₀:0<RT₀):
    ∃ RT C₁₇ C₈ C₁' B:ℝ,0<RT∧RT₀≤RT∧1≤C₁₇∧1≤C₈∧0<C₁'∧0<B∧
      ∃ N:ℕ,∀ (X Y:Full C Λ)(hX:X.sat∈𝓒)(hY:Y.sat∈𝓒)
      (W:Sb X (D _ hX)),N≤X.k→N≤W.q→
      C₁₇*UU W.p≤W.q→Y.n=X.n*W.q→Y.k=W.q→Y.U=UU W.p→
      ∀ θ:ℝ,W.q=⌊(W.p:ℝ)^(θ/2)⌋₊→
      ∀ p k:ℕ,2≤k→X.n=p*k→X.k=k→
      ∀ cPar cSib:ℂ,cPar∈attractingPeriodLocus Deg.d (p*k)→
        cSib∈attractingPeriodLocus Deg.d (p*k*W.q)→
      ∀ (APar:HyperbolicMultiplierChart Deg.d (p*k) cPar)
        (ASib:HyperbolicMultiplierChart Deg.d (p*k*W.q) cSib)
        (FPar FSib:ℂ→ℂ),
      ContinuousOn FPar (closedBall (0:ℂ) 1)→EqOn FPar APar.ψ (ball 0 1)→
      ContinuousOn FSib (closedBall (0:ℂ) 1)→EqOn FSib ASib.ψ (ball 0 1)→
      FPar 1=X.Y.ψ 1→
      (∀ J:ℝ,0<J→(sJ J).re<Λ→X.Y.ψ (Real.exp (-1/J))=APar.ψ (diskRad J))→
      (∀ J:ℝ,0<J→(sJ J).re<Λ→Y.Y.ψ (Real.exp (-1/J))=ASib.ψ (diskRad J))→
      Lem2 X ‖deriv APar.ψ 0‖ C₂ C₀ RT₀→
      ∀ z:ℂ,ExactPeriodicPoint Deg.d (X.Y.ψ 1) z p→
      IsPrimitiveRoot (cycleMultiplier Deg.d (X.Y.ψ 1) z p) k→
      ∀ ζ:ℂ,ζ=Complex.exp (2*(Real.pi:ℂ)*Complex.I/(((Deg.d-1:ℕ):ℂ)*(W.q:ℂ)))→
      ‖ζ‖=1→IsPrimitiveRoot (ζ^(Deg.d-1)) W.q→FSib 1=FPar ζ→
      ∀ a:ℂ,Par Y Φ (W.ga W.q) (W.ga (W.q-1))→Wk Y Φ (W.ga W.q) (W.ga (W.q-1)) a→
      ∃ i:Item 𝓒 D θ Φ RT C₀ C₁₇ C₈ C₁' B B,
        i.X=X∧i.W.toRec=W.toRec := by
  obtain ⟨RT₁,hRT₁,hRec⟩:=uniform_reciprocal_chart (Real.exp_pos Λ)
  let RT:=max RT₀ RT₁
  have hRT:0<RT:=hRT₀.trans_le (le_max_left _ _)
  obtain ⟨N₁,C₁₇,hC₁₇,hStart⟩:=actual_start_gam hC hEntry hC₂ hC₀ hRT
  obtain ⟨ε,η,K,B,hε,hη,hK,hB,h24⟩:=actual_sibling_lem24 (C:=C) (Λ:=Λ) RT
  obtain ⟨N₂,C₈,hC₈,hTail⟩:=actual_tail_in_physical_chart hC hEntry hη
  obtain ⟨N₃,hN₃⟩:=exists_nat_gt K
  let N:=max N₁ (max N₂ N₃)
  let C₁':=max 1 (1/ε)
  have hC₁':0<C₁':=one_pos.trans_le (le_max_left _ _)
  have hCe:1/C₁'≤ε:=by
    rw [div_le_iff₀ hC₁']
    have h:1/ε≤C₁':=le_max_right _ _
    have := (div_le_iff₀ hε).1 h
    linarith
  refine ⟨RT,C₁₇,C₈,C₁',B,hRT,le_max_left _ _,hC₁₇,hC₈,hC₁',hB,N,?_⟩
  intro X Y hX hY W hNX hNq hStartQ hYn hYk hYU θ hθ p k hk hXn hXk cPar cSib hcPar hcSib APar ASib FPar FSib hFPar hEqPar hFSib hEqSib hF1 hRadX hRadY hL z hz hPrim ζ hζeq hζ hζPrim hAttach a hParY hWakeY
  obtain ⟨Ψ,aPar,β,hPar',hWake'⟩:=W.wake
  obtain ⟨hPar,hWake⟩:=actual_same_external_pair E hE hExt hPar' hWake'
  have hL':Lem2 X ‖deriv APar.ψ 0‖ C₂ C₀ RT:=
    ⟨hL.pos,hL.lower,hL.upper,fun T hT hIm=>hL.up T ((le_max_left _ _).trans_lt hT) hIm⟩
  have hKq:K<(W.q:ℝ):=hN₃.trans_le (by exact_mod_cast (show N₃≤W.q from
    (le_max_right N₂ N₃).trans ((le_max_right N₁ (max N₂ N₃)).trans hNq)))
  have hzF:ExactPeriodicPoint Deg.d (FPar 1) z p:=hF1.symm ▸ hz
  have hPrimF:IsPrimitiveRoot (cycleMultiplier Deg.d (FPar 1) z p) k:=hF1.symm ▸ hPrim
  obtain ⟨ψS,hψ,hψ0,hψ1,hψMark,h24',hCenter,hPower⟩:=h24 X p k W.q hk W.q2 hKq
    cPar cSib hcPar hcSib APar ASib FPar FSib hFPar hEqPar hFSib hEqSib hRadX z hzF hPrimF ζ hζeq hζ hζPrim hAttach
  have hCen:∃ v τ:ℂ,SibP.Tq W.toRec.q v τ∧‖τ‖≤B∧W.toRec.comp.u W.toRec.q v=0:=by
    obtain ⟨v,τ,hv,hτ,hc⟩:=hCenter
    refine ⟨v,τ,hv,hτ,?_⟩
    rw [SibP.Rec.comp_u]
    change orbitPoint Deg.d (X.Y.ψ (exp v)) 0 (X.n*W.q)=0
    rw [hXn,←hc,ASib.ψ_zero]
    exact ASib.center_exact.periodic.2
  obtain ⟨hInj,hDiff⟩:=hRec X.Y.ψ hPar.inj X.Y.ψ_diff
  have hDom:{T:ℂ|RT<‖T‖}⊆{T:ℂ|RT₁<‖T‖}:=by
    intro T hT
    change RT₁<‖T‖
    change RT<‖T‖ at hT
    exact (le_max_right RT₀ RT₁).trans_lt hT
  have hStartQ':C₁₇*X.U≤W.q:=by rw [W.Ueq];exact hStartQ
  have hStartN:N₁≤X.k:=(le_max_left _ _).trans hNX
  obtain ⟨τ,hStart',hτ⟩:=hStart X hX hStartN Φ W.A W.B W.AB W.width _ β rfl aPar hPar hWake _ hL' W.q W.q2 hStartQ'
  have hTailN:N₂≤Y.k:=by rw [hYk];exact (le_max_left N₂ N₃).trans ((le_max_right N₁ (max N₂ N₃)).trans hNq)
  let i:Item 𝓒 D θ Φ RT C₀ C₁₇ C₈ C₁' B B:={
    X:=X
    hX:=hX
    W:=W
    ψS:=ψS
    cycle:=⟨p,z,by change X.n=X.k*p;rw [hXn,hXk,mul_comm],hz,by change IsPrimitiveRoot (cycleMultiplier Deg.d (X.Y.ψ 1) z p) X.k; rwa [hXk]⟩
    q_def:=hθ
    cen:=hCen
    inj:=hInj.mono hDom
    diff:=hDiff.mono hDom
    im_tau:=fun d _ τ hAt=>actual_im_tau hPar hWake hRT hL' hAt
    start:=⟨τ,hStart',by rwa [W.Ueq] at hτ⟩
    tail:=fun t ht=>hTail Y hY hTailN ψS ASib.ψ hψ hPower hRadY Φ _ _ _ a hParY hWakeY (Or.inl rfl)
      X.n W.q hYn (by have:=W.q2;omega) t (by rwa [hYU])
    lem24:=fun ν hν=>h24' ν (hν.trans_le (by linarith [hCe])) }
  exact ⟨i,rfl,rfl⟩
end GeneralMultibrot.ActualSibling21
