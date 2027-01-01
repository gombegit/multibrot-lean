/- Actual center radial estimate of Lemma 11.1 from the genuine §9.4
simultaneous shortening and the genuine Prop10.7 admissible-path
bound. All endpoint geometry is already proved; no future-return
or sector assumption is hidden in this arithmetic step. -/
module
public import GeneralMultibrot.UnboundedActualProp95a
public import GeneralMultibrot.UnboundedActualFrameSideSeed
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualPairPath GeneralMultibrot.UnboundedActualFrameUndo
open GeneralMultibrot.UnboundedActualProp95a
open GeneralMultibrot.UnboundedActualCapSideSeed GeneralMultibrot.UnboundedActualFrameSideSeed
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.UnboundedActualLemma111
set_option maxHeartbeats 2700000
variable [Deg:CuspDegree]

/-- The exact initial-length statement needed from Prop10.7. -/
def InitialLength {C:ℝ} (F:Frame C) {c:ℂ}
    (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple) (C₁₀ L:ℝ):Prop:=
  ∀ i α θ V s,α∈Ioo (-(1/2):ℝ) (1/2)→
      Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→
      End Deg.d Deg.hd c (F.P i) (T i).A α θ V→
      (F.n:ℝ)*L^2≤s→
      PairLen Deg.d F.n c G (F.P i) (T i).A α V s (C₁₀*L)

def Simultaneous {C:ℝ} (F:Frame C) {c:ℂ}
    (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple) (B₀ C₁₁ L:ℝ):Prop:=
  ∀ K≥2,∀τ:ℕ,B₀*(Real.log (2*K)+Real.log L)≤τ→
    Shortening F G T τ K (Real.log F.k+C₁₁*(1+τ+Real.sqrt K))

lemma log_le_two_sqrt {L:ℝ} (hL:0<L):Real.log L≤2*Real.sqrt L:=by
  have hS:=Real.sqrt_pos.2 hL
  have h:=Real.log_le_sub_one_of_pos hS
  have he:Real.log L=2*Real.log (Real.sqrt L):=by
    calc Real.log L=Real.log ((Real.sqrt L)^2):=by rw [Real.sq_sqrt hL.le]
      _=2*Real.log (Real.sqrt L):=by rw [Real.log_pow];norm_num
  linarith

lemma choice {C:ℝ} (hC:1≤C):
    ∃ c₃:ℝ,1≤c₃∧∀L:ℝ,c₃≤Real.sqrt L→2≤C*L∧1≤L∧
      (⌈C*(Real.log (2*(C*L))+Real.log L)⌉₊:ℝ)+1≤L^2∧
      C*(1+⌈C*(Real.log (2*(C*L))+Real.log L)⌉₊+Real.sqrt (C*L))≤C*(1+c₃+C)*Real.sqrt L:=by
  have hl:0≤Real.log (2*C):=Real.log_nonneg (by linarith)
  refine ⟨C*Real.log (2*C)+4*C+3,by nlinarith [mul_nonneg (by linarith:0≤C) hl],?_⟩
  intro L hL
  set c₃:=C*Real.log (2*C)+4*C+3 with hc₃
  have hCl:=mul_nonneg (by linarith:0≤C) hl
  set x:=Real.sqrt L with hx
  have hx1:2≤x:=by linarith
  have hL0:0<L:=by by_contra! h;rw [hx,Real.sqrt_eq_zero_of_nonpos h] at hx1;linarith
  have hxL:x^2=L:=Real.sq_sqrt hL0.le
  have hL4:4≤L:=by rw [←hxL];nlinarith
  have h1:Real.log L≤2*x:=log_le_two_sqrt (Deg:=Deg) hL0
  have h2:Real.log (2*(C*L))=Real.log (2*C)+Real.log L:=by rw [←mul_assoc,Real.log_mul (by positivity) hL0.ne']
  have hlL:0≤Real.log L:=Real.log_nonneg (by linarith)
  have h3:(⌈C*(Real.log (2*(C*L))+Real.log L)⌉₊:ℝ)+2≤c₃*x:=by
    have h4:=(Nat.ceil_lt_add_one (show 0≤C*(Real.log (2*(C*L))+Real.log L) by rw [h2];positivity)).le
    have h5:C*(Real.log (2*(C*L))+Real.log L)≤C*(Real.log (2*C)+4*x):=
      mul_le_mul_of_nonneg_left (by rw [h2];linarith) (by linarith)
    rw [hc₃];nlinarith
  have h6:Real.sqrt (C*L)≤C*x:=by
    rw [Real.sqrt_mul (by linarith),←hx];gcongr
    rw [Real.sqrt_le_left (by linarith)];nlinarith
  refine ⟨by nlinarith,by linarith,?_,?_⟩
  · have h7:c₃*x≤L^2:=by
      have h8:c₃*x≤x*x:=by gcongr
      nlinarith
    linarith
  · have h8:1+(⌈C*(Real.log (2*(C*L))+Real.log L)⌉₊:ℝ)+Real.sqrt (C*L)≤(1+c₃+C)*x:=by nlinarith
    exact (mul_le_mul_of_nonneg_left h8 (by linarith)).trans (le_of_eq (by ring))

/-- True radial cost at the critical-value phase, with uniform
log k + O(√L) for every pair at depth at least 2nL². -/
theorem actual_radial_from_initial_length {C B₀ C₁₁ C₁₀:ℝ}
    (hC:1≤C) (hB₀:2≤B₀) (hC₁₁:0<C₁₁) (hC₁₀:0<C₁₀):
    ∃ Lmin X:ℝ,1≤Lmin∧0<X∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
      (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
      (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)),
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀ L:ℝ,Lmin≤L→InitialLength F G T C₁₀ L→Simultaneous F G T B₀ C₁₁ L→
      ∀(i:ℤ),idx F.n i=1→∀{α θ:ℝ} {V:ℝ→ℂ} {s:ℝ},α∈Ioo (-(1/2):ℝ) (1/2)→
        Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→
        End Deg.d Deg.hd c (F.P i) (T i).A α θ V→2*(F.n:ℝ)*L^2≤s→
        dd 0 (V s)≤Real.log F.k+X*Real.sqrt L:=by
  obtain ⟨Ca,hCa,ha⟩:=actual_prop95a (Deg:=Deg) hC
  let D:=max B₀ (max C₁₀ C₁₁)
  have hD:1≤D:=by dsimp [D];linarith [le_max_left B₀ (max C₁₀ C₁₁)]
  have hDB:B₀≤D:=le_max_left _ _
  have hD10:C₁₀≤D:=(le_max_left _ _).trans (le_max_right _ _)
  have hD11:C₁₁≤D:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨c₃,hc₃,hChoose⟩:=choice (Deg:=Deg) hD
  let X:=D*(1+c₃+D)
  refine ⟨c₃^2,X,by nlinarith,by dsimp [X];positivity,?_⟩
  intro F c hc G T hS hT hTau L hL hInitial h94 i hi α θ V s hα hPair hEnd hs
  have hx:c₃≤Real.sqrt L:=by rw [Real.le_sqrt (by linarith) (by nlinarith)];exact hL
  obtain ⟨hK,hL1,hτL,hτB⟩:=hChoose L hx
  let K:=D*L
  let τ:ℕ:=⌈D*(Real.log (2*K)+Real.log L)⌉₊
  have hK2:2≤K:=hK
  have hτ₀:D*(Real.log (2*K)+Real.log L)≤τ:=Nat.le_ceil _
  have hτ₁:B₀*(Real.log (2*K)+Real.log L)≤τ:=
    (mul_le_mul_of_nonneg_right hDB (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg hL1))).trans hτ₀
  let R:=Real.log F.k+C₁₁*(1+τ+Real.sqrt K)
  have hn:0<(F.n:ℝ):=by exact_mod_cast F.n_pos
  have hA:=ha F c hc G T hS hT hTau K R (L^2) (s/F.n) τ (by positivity)
    (fun j α θ V t hα hP hE ht _=>(hInitial j α θ V t hα hP hE ht).mono (mul_le_mul_of_nonneg_right hD10 (by linarith)))
    (h94 K hK2 τ hτ₁)
  have hs₁:(F.n:ℝ)*(L^2+τ+1)≤s:=by
    have hh:(τ:ℝ)+1≤L^2:=hτL
    calc _≤(F.n:ℝ)*(2*L^2):=mul_le_mul_of_nonneg_left (by linarith) hn.le
      _≤s:=by nlinarith
  have hs₂:s≤(F.n:ℝ)*(s/F.n):=by rw [mul_div_cancel₀ _ hn.ne']
  have hR:dd 0 (V s)≤R:=(hA i hα hPair hEnd hs₁ hs₂).2 hi
  have ht:(1:ℝ)+τ+Real.sqrt K≥0:=by positivity
  have hR':C₁₁*(1+τ+Real.sqrt K)≤X*Real.sqrt L:=
    (mul_le_mul_of_nonneg_right hD11 ht).trans hτB
  dsimp [R] at hR
  linarith

lemma SideSeed.mono {d n:ℕ} {hd:2≤d} {c:ℂ} {G:MarkedPhaseFamily d n c} {j:ℕ}
    {Q A:ℂ→ℂ} {a b τ ρ ρ':ℝ} (h:SideSeed d n hd c G j Q A a b τ ρ) (hρ:ρ≤ρ'):
    SideSeed d n hd c G j Q A a b τ ρ':=by
  intro r w θ hw hθ hside
  obtain ⟨y,hy,hyI,he,hL⟩:=h r w θ hw hθ hside
  refine ⟨y,hy,hyI,he,?_⟩
  intro V hVc hVl hVe s hs
  obtain ⟨t,ht,hdd⟩:=hL V hVc hVl hVe s hs
  exact ⟨t,ht,hdd.trans hρ⟩

/-- Genuine Lemma 11.2(a) SideSeed from §9.4 and Prop10.7, at the
correct physical critical-value phase. Uniform O(√L) arm distance,
all actual d-adic preimages, including vertex and boundary limits. -/
theorem actual_side_seed_from_initial_length {C B₀ C₁₁ C₁₀:ℝ}
    (hC:1≤C) (hB₀:2≤B₀) (hC₁₁:0<C₁₁) (hC₁₀:0<C₁₀):
    ∃ Lmin X:ℝ,1≤Lmin∧0<X∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
      (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
      (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)),
      (∀i,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀ L:ℝ,Lmin≤L→InitialLength F G T C₁₀ L→Simultaneous F G T B₀ C₁₁ L→
      ∀(i:ℤ),idx F.n i=1→∀a b:ℝ,a<b→b<a+1→
      a∈landingAngles Deg.d Deg.hd c (G.H (idx F.n i) 1)→
      b∈landingAngles Deg.d Deg.hd c (G.H (idx F.n i) 1)→
      (∀θ∈Ioo a b,θ∉landingAngles Deg.d Deg.hd c (G.H (idx F.n i) 1))→
      orbitPoint Deg.d c 0 (idx F.n i)∈connectedComponentIn
        (actualClosedRay Deg.hd c a (G.H (idx F.n i) 1)∪actualClosedRay Deg.hd c b (G.H (idx F.n i) 1))ᶜ
        (physicalStrip Deg.hd c (1,(a+b)/2))→
      SideSeed Deg.d F.n Deg.hd c G (idx F.n i) (F.P i) (T i).A a b (2*(F.n:ℝ)*L^2) (X*Real.sqrt L):=by
  obtain ⟨Lmin,X,hLmin,hX,hRad⟩:=actual_radial_from_initial_length (Deg:=Deg) hC hB₀ hC₁₁ hC₁₀
  obtain ⟨B,hB,hSeed⟩:=actual_frame_side_seed_from_radial_bound (Deg:=Deg) hC
  refine ⟨Lmin,X+B,hLmin,by linarith,?_⟩
  intro F c hc G T hS hT hCon hTau L hL hLen h94 i hi a b hab hb1 ha hb hNo hZ
  have hs:=hSeed F c hc hS hCon G T hT hTau i a b (2*(F.n:ℝ)*L^2) (X*Real.sqrt L) (by positivity) hab hb1 ha hb hNo hZ
    (fun α hα θ hPair V hEnd s h=>hRad F c hc G T hS hT hTau L hL hLen h94 i hi hα hPair hEnd h)
  have hS1:1≤Real.sqrt L:=by rw [Real.le_sqrt (by norm_num) (by linarith)];linarith
  exact SideSeed.mono hs (by nlinarith [mul_le_mul_of_nonneg_left hS1 (show 0≤B by linarith)])

end GeneralMultibrot.UnboundedActualLemma111
