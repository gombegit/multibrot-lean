/- Fully concrete actual ordinary PLY marked loop from a genuine Basic
cap and its checked final physical capture. No abstract motion Boundary,
matching of ray labels, near-cycle estimates, or terminal landing
hypothesis remains here. Only the actual little return and true
repelling/touching characteristic mark are input. -/
module
public import GeneralMultibrot.ActualContainConcreteOrdinaryLoop
public import GeneralMultibrot.ActualContainBasicProfiles
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot.ActualContainRadialSteps GeneralMultibrot.UnboundedActualCaptureBasic
open GeneralMultibrot.UnboundedActualCapturedTails GeneralMultibrot.UnboundedActualMotionBoundaryProfile
open GeneralMultibrot.UnboundedActualCenterCurveLabel GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.UnboundedPLYExterior GeneralMultibrot.UnboundedPLYActualValuePhase
open GeneralMultibrot.UnboundedPLYLoopMetric GeneralMultibrot.UnboundedPLYEnclosingLoop
open GeneralMultibrot.UnboundedPLYActualAnnulus GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualContain
set_option maxHeartbeats 2800000

/-- The actual final disk is the literal affine image of the unit disk;
this also establishes the connected open continuation parameter domain. -/
lemma last_image_ball (ζ:ℂ){ε:ℝ}(hε:0<ε):last ζ ε '' ball (0:ℂ) 1=ball (last ζ ε 0) (ε/4):=by
  ext u;constructor
  · rintro ⟨s,hs,rfl⟩
    rw [mem_ball_iff_norm]
    have he:last ζ ε s-last ζ ε 0=((ε/4:ℝ):ℂ)*s:=by unfold last;ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    simpa only [mul_one] using (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hs) (show 0<ε/4 by positivity))
  · intro hu
    let s:ℂ:=(u-last ζ ε 0)/((ε/4:ℝ):ℂ)
    have hr:0<ε/4:=by positivity
    have hs:s∈ball (0:ℂ) 1:=by
      dsimp [s]
      rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_lt_one hr]
      exact mem_ball_iff_norm.1 hu
    have hne:((ε/4:ℝ):ℂ)≠0:=by exact_mod_cast hr.ne'
    refine ⟨s,hs,?_⟩
    calc last ζ ε s=last ζ ε 0+((ε/4:ℝ):ℂ)*s:=by unfold last;ring
       _=u:=by dsimp only [s];rw [mul_div_cancel₀ _ hne];ring

/-- Actual same-family transport of a real center cap to a marked
short loop around the ENTIRE actual terminal little Julia set. -/
theorem actual_ordinary_loop_from_basic_capture {S₀ B₀ a₀:ℝ}(hS:1 ≤ S₀)(hB:0 ≤ B₀)(ha₀:0 < a₀)(m₀:ℕ):
    ∃E:ℝ,0 < E∧
    ∀{d p k N l:ℕ}{x ε:ℝ}(hx:1 ≤ x)(hε:0<ε)(hε1:ε ≤ 1)(hεmin:a₀/x^m₀ ≤ ε)
    {ζ:ℂ}(hζ:‖ζ‖=1){t:ℂ}(ht:‖t‖ ≤ 1/2)
    {c₀:ℂ}(hC:IsCenter d c₀ (p*k))(A:HyperbolicMultiplierChart d (p*k) c₀)(hCenter:A.center=c₀)
    {Ψ Z B:ℂ → ℂ}(F:Basic d p k N (ball (0:ℂ) 1∪ball ζ ε) Ψ Z B)
    (hEq:EqOn Ψ A.ψ (ball (0:ℂ) 1))(hl:l+1 ≤ N)
    {a b:ℝ}(hab:a < b)(hb1:b < a+1)(hPer:∀σ,phaseAngle (pairAngle a b σ)^(d^(p*k))=phaseAngle (pairAngle a b σ))
    (hcμ:Ψ (last ζ ε t)∈multibrotSet d)
    {U₀ A₀:Set ℂ}(hUo:IsOpen U₀)(hUb:Bornology.IsBounded U₀)(hUc:IsConnected U₀)
    {J:ℝ → ℂ}{T:Set ℝ}(C:CenterCurve F.hd c₀ (l*(p*k)) a b (B 0) U₀ J T)
    (hD1:closedBall (orbitPoint d c₀ 0 1) (spacing (centerMarks d c₀) (orbitPoint d c₀ 0 1)/(16*S₀))⊆U₀)
    (hD:∀i:Fin (p*k),i.val≠1 → closedBall (orbitPoint d c₀ 0 i.val) (spacing (centerMarks d c₀) (orbitPoint d c₀ 0 i.val)/(16*S₀))⊆A₀)
    (hY:IsOpen (closure U₀∪A₀)ᶜ)
    {γ:ℝ → ℂ}(hγ:Enclosing (closure U₀) A₀ γ)(hSmooth:PwSmooth γ)
    (hLen:len (closure U₀∪A₀)ᶜ γ ≤ ENNReal.ofReal (Real.exp (B₀*Real.sqrt x)))
    {j:ℕ}{V:ℂ → Set ℂ}{g:ℂ → ℂ → ℂ}
    (TC:TailInput d (p*k) N ((l+1)*(p*k)) j (last ζ ε '' ball (0:ℂ) 1) Ψ B
      (fun σ τ μ=>dynamicalDepthPoint d F.hd (Ψ μ) (pairAngle a b σ) τ) V g)
    (L:LittleReturn d (Ψ (last ζ ε t)) (p*k))
    (hU:L.U=connectedComponentIn (((criticalIter d (Ψ (last ζ ε t)))^[p*k])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ,0 < i → i < p*k → (criticalIter d (Ψ (last ζ ε t)))^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    (hα:B (last ζ ε t)∈criticalIter d (Ψ (last ζ ε t)) '' littleFill L)
    (hRep:1<‖deriv ((criticalIter d (Ψ (last ζ ε t)))^[p*k]) (B (last ζ ε t))‖),
    let K:=criticalIter d (Ψ (last ζ ε t)) '' littleFill L
    ∃φ Θ:ℂ → ℂ,Ext K φ Θ∧∃β:ℝ → ℂ,PwSmooth β∧
      MarkedLoop (K∪otherCriticalValues d (Ψ (last ζ ε t)) (p*k))ᶜ φ β∧
      len (K∪otherCriticalValues d (Ψ (last ζ ε t)) (p*k))ᶜ β ≤ ENNReal.ofReal (Real.exp (E*Real.sqrt x)):=by
  obtain ⟨ρ,E,hρ,hρ1,hE,hLoop⟩:=actual_concrete_ordinary_loop_budget hS hB ha₀ m₀
  refine ⟨E,hE,?_⟩
  intro d p k N l x ε hx hε hε1 hεmin ζ hζ t ht c₀ hC A hCenter Ψ Z B F hEq hl a b hab hb1 hPer hcμ
    U₀ A₀ hUo hUb hUc J T C hD1 hD hY γ hγ hSmooth hLen j V g TC L hU hVc hVb hVf hSkip h0 hα hRep
  dsimp only
  have hn:1 < p*k:=by have:=F.hp;have:=F.hk;nlinarith
  have hN2:2 ≤ N:=F.hN
  let S:=last ζ ε '' ball (0:ℂ) 1
  have hSo:IsOpen S:=by
    change IsOpen (last ζ ε '' ball (0:ℂ) 1)
    rw [last_image_ball ζ hε];exact isOpen_ball
  have hSc:Convex ℝ S:=by
    change Convex ℝ (last ζ ε '' ball (0:ℂ) 1)
    rw [last_image_ball ζ hε];exact convex_ball _ _
  have hSD:S⊆ball (0:ℂ) 1∪ball ζ ε:=by rintro _ ⟨v,hv,rfl⟩;exact Or.inr (last_domain hζ hε hε1 hv).1
  have hM:∀μ∈ball (0:ℂ) 1,Ψ μ∈multibrotSet d:=by
    intro μ hμ;rw [hEq hμ];exact hyperbolicComponent_closure_subset_multibrot F.hd _ (subset_closure (A.ψ_maps hμ))
  have hmn:(l+1)*(p*k) ≤ N*(p*k):=Nat.mul_le_mul_right _ hl
  obtain ⟨B₀',B₁'⟩:=actual_basic_boundaries F hM hab hb1 hSo hSc hSD hmn TC
  let Y:=tail (p*k) (fun σ τ μ=>dynamicalDepthPoint d F.hd (Ψ μ) (pairAngle a b σ) τ) g j
  have htb:t∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (ht.trans_lt (by norm_num))
  have hμ:last ζ ε t∈S:=⟨t,htb,rfl⟩
  have hμ₀:last ζ ε 0∈S:=⟨0,mem_ball_self one_pos,rfl⟩
  have hAnchor:last ζ ε 0∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,last,mul_zero,add_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith:0 ≤ 1-ε/16),hζ,mul_one]
    linarith
  have hProfiles:=actual_basic_tail_profile F hSo hSc hSD hPer TC
  obtain ⟨hYc,hYG,hYb,hYInit,hOrd,hYl⟩:=hProfiles _ hμ
  have hMatch:∀σ:Bool,∀τ:ℝ,0<τ → Y σ τ (last ζ ε 0)=dynamicalDepthPoint d F.hd (Ψ (last ζ ε 0)) (pairAngle a b σ) τ:=
    (hProfiles _ hμ₀).2.2.2.2.1 (hM _ hAnchor)
  have h0D:0∈ball (0:ℂ) 1∪ball ζ ε:=F.dom0 (mem_ball_self one_pos)
  have hcEq:Ψ 0=c₀:=by rw [hEq (mem_ball_self one_pos),A.ψ_zero,hCenter]
  have hα0:(criticalIter d c₀)^[p*k] (B 0)=B 0:=by rw [←hcEq];exact (F.old_return h0D).2
  have hαF: (criticalIter d (Ψ (last ζ ε t)))^[p*k] (B (last ζ ε t))=B (last ζ ε t):=(F.old_return (hSD hμ)).2
  have hNLong:2*(p*k)≤4*N*(p*k):=Nat.mul_le_mul_right _ (by omega)
  have hNlLong:(l+1)*(p*k)≤4*N*(p*k):=hmn.trans (Nat.mul_le_mul_right _ (by omega))
  exact hLoop F.hd hn hNLong hNlLong
    hx hε hε1 hεmin hζ ht hC A hCenter F.ΨA F.ZA F.Z0 hEq F.ZP F.noRepeat hab hcμ hUo hUb hUc C hα0 hD1 hD hY hγ hSmooth hLen
    B₀' B₁' hMatch L hU hVc hVb hVf hSkip h0 hα hαF hYc hYG hYb (hYl hRep) (hPer false) (hYInit false)

end GeneralMultibrot.ActualContain
