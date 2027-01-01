/- Actual center radial estimate of Lemma 11.1 from the genuine §9.4
simultaneous shortening and the genuine Prop10.7 admissible-path
bound. All endpoint geometry is already proved; no future-return
or sector assumption is hidden in this arithmetic step. -/
module
public import GeneralMultibrot.UnboundedActualProp95a
public import GeneralMultibrot.UnboundedActualFrameSideSeed
public import GeneralMultibrot.UnboundedActualLemma111
public import GeneralMultibrot.UnboundedNonfixedProp95a
public import GeneralMultibrot.UnboundedNonfixedFrameSideSeed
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
open GeneralMultibrot.UnboundedActualLemma111 GeneralMultibrot.UnboundedNonfixedPairs GeneralMultibrot.UnboundedNonfixedProp95a GeneralMultibrot.UnboundedNonfixedFrameSideSeed
namespace GeneralMultibrot.UnboundedNonfixedLemma111
set_option maxHeartbeats 2700000
variable [Deg:CuspDegree]

def InitialLengthNF {C:ℝ} (F:Frame C) {c:ℂ}
    (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple) (C₁₀ L:ℝ):Prop:=
  ∀ i α θ V s,α∈Ioo (-(1/2):ℝ) (1/2)→
      Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→NF Deg.d α→
      End Deg.d Deg.hd c (F.P i) (T i).A α θ V→
      (F.n:ℝ)*L^2≤s→
      PairLen Deg.d F.n c G (F.P i) (T i).A α V s (C₁₀*L)

/-- True radial cost at the critical-value phase, with uniform
log k + O(√L) for every pair at depth at least 2nL². -/
theorem actual_nonfixed_radial_from_initial_length {C B₀ C₁₁ C₁₀:ℝ}
    (hC:1≤C) (hB₀:2≤B₀) (hC₁₁:0<C₁₁) (hC₁₀:0<C₁₀):
    ∃ Lmin X:ℝ,1≤Lmin∧0<X∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
      (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
      (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)),
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀ L:ℝ,Lmin≤L→InitialLengthNF F G T C₁₀ L→Simultaneous F G T B₀ C₁₁ L→
      ∀(i:ℤ),idx F.n i=1→∀{α θ:ℝ} {V:ℝ→ℂ} {s:ℝ},α∈Ioo (-(1/2):ℝ) (1/2)→
        Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→NF Deg.d α→
        End Deg.d Deg.hd c (F.P i) (T i).A α θ V→2*(F.n:ℝ)*L^2≤s→
        dd 0 (V s)≤Real.log F.k+X*Real.sqrt L:=by
  obtain ⟨Ca,hCa,ha⟩:=actual_nonfixed_prop95a (Deg:=Deg) hC
  let D:=max B₀ (max C₁₀ C₁₁)
  have hD:1≤D:=by dsimp [D];linarith [le_max_left B₀ (max C₁₀ C₁₁)]
  have hDB:B₀≤D:=le_max_left _ _
  have hD10:C₁₀≤D:=(le_max_left _ _).trans (le_max_right _ _)
  have hD11:C₁₁≤D:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨c₃,hc₃,hChoose⟩:=choice (Deg:=Deg) hD
  let X:=D*(1+c₃+D)
  refine ⟨c₃^2,X,by nlinarith,by dsimp [X];positivity,?_⟩
  intro F c hc G T hS hT hTau L hL hInitial h94 i hi α θ V s hα hPair hNF hEnd hs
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
    (fun j α θ V t hα hP hNF hE ht _=>(hInitial j α θ V t hα hP hNF hE ht).mono (mul_le_mul_of_nonneg_right hD10 (by linarith)))
    (h94 K hK2 τ hτ₁)
  have hs₁:(F.n:ℝ)*(L^2+τ+1)≤s:=by
    have hh:(τ:ℝ)+1≤L^2:=hτL
    calc _≤(F.n:ℝ)*(2*L^2):=mul_le_mul_of_nonneg_left (by linarith) hn.le
      _≤s:=by nlinarith
  have hs₂:s≤(F.n:ℝ)*(s/F.n):=by rw [mul_div_cancel₀ _ hn.ne']
  have hR:dd 0 (V s)≤R:=(hA i hα hPair hNF hEnd hs₁ hs₂).2 hi
  have ht:(1:ℝ)+τ+Real.sqrt K≥0:=by positivity
  have hR':C₁₁*(1+τ+Real.sqrt K)≤X*Real.sqrt L:=
    (mul_le_mul_of_nonneg_right hD11 ht).trans hτB
  dsimp [R] at hR
  linarith

/-- Genuine Lemma 11.2(a) SideSeed from §9.4 and Prop10.7, at the
correct physical critical-value phase. Uniform O(√L) arm distance,
all actual d-adic preimages, including vertex and boundary limits. -/
theorem actual_nonfixed_side_seed_from_initial_length {C B₀ C₁₁ C₁₀:ℝ}
    (hC:1≤C) (hB₀:2≤B₀) (hC₁₁:0<C₁₁) (hC₁₀:0<C₁₀):
    ∃ Lmin X:ℝ,1≤Lmin∧0<X∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
      (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
      (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)),
      (∀i,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀ L:ℝ,Lmin≤L→InitialLengthNF F G T C₁₀ L→Simultaneous F G T B₀ C₁₁ L→
      ∀(i:ℤ),idx F.n i=1→∀a b:ℝ,a<b→b<a+1→
      a∈landingAngles Deg.d Deg.hd c (G.H (idx F.n i) 1)→
      b∈landingAngles Deg.d Deg.hd c (G.H (idx F.n i) 1)→
      (∀θ∈Ioo a b,θ∉landingAngles Deg.d Deg.hd c (G.H (idx F.n i) 1))→
      orbitPoint Deg.d c 0 (idx F.n i)∈connectedComponentIn
        (actualClosedRay Deg.hd c a (G.H (idx F.n i) 1)∪actualClosedRay Deg.hd c b (G.H (idx F.n i) 1))ᶜ
        (physicalStrip Deg.hd c (1,(a+b)/2))→
      SideSeed Deg.d F.n Deg.hd c G (idx F.n i) (F.P i) (T i).A a b (2*(F.n:ℝ)*L^2) (X*Real.sqrt L):=by
  obtain ⟨Lmin,X,hLmin,hX,hRad⟩:=actual_nonfixed_radial_from_initial_length (Deg:=Deg) hC hB₀ hC₁₁ hC₁₀
  obtain ⟨B,hB,hSeed⟩:=actual_nonfixed_frame_side_seed_from_radial_bound (Deg:=Deg) hC
  refine ⟨Lmin,X+B,hLmin,by linarith,?_⟩
  intro F c hc G T hS hT hCon hTau L hL hLen h94 i hi a b hab hb1 ha hb hNo hZ
  have hs:=hSeed F c hc hS hCon G T hT hTau i a b (2*(F.n:ℝ)*L^2) (X*Real.sqrt L) (by positivity) hab hb1 ha hb hNo hZ
    (fun α hα θ hPair hNF V hEnd s h=>hRad F c hc G T hS hT hTau L hL hLen h94 i hi hα hPair hNF hEnd h)
  have hS1:1≤Real.sqrt L:=by rw [Real.le_sqrt (by norm_num) (by linarith)];linarith
  exact SideSeed.mono hs (by nlinarith [mul_le_mul_of_nonneg_left hS1 (show 0≤B by linarith)])


end GeneralMultibrot.UnboundedNonfixedLemma111
