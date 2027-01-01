/- General-degree actual marked return transport, Kurik Sibling21 §§1–3 (Apache-2.0). -/
module
public import GeneralMultibrot.UnboundedSibling21OneBlock
public import GeneralMultibrot.ActualHolomorphicMotion
public import GeneralMultibrot.SatelliteTwoCoordsLoc
public import GeneralMultibrot.UnboundedSibling20Final
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot (f)
open GeneralMultibrot.SibP
open GeneralMultibrot.Passage (Comp Est C0 cw Nn)
open GeneralMultibrot.ActualSibling20
open GeneralMultibrot.FiniteRootSheets
variable [Deg:CuspDegree]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
open GeneralMultibrot.Passage (C0 cw)
open GeneralMultibrot.SatelliteTwoCoords (Loc Big Om cOm Root)
open GeneralMultibrot.SatelliteChains (JJ ll At Near)
open GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.ParamRays (rayG rayPt dp Full)
open GeneralMultibrot.ActualParamRayExterior
open GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualSibling19 (Sb)
/-! ## The objects of `Chains.Ray` for a record -/

open Classical in
/-- `τ = T - q` at the depth `d`, where `|τ| ≤ q^{1/3}` -/
noncomputable def tauF (RT : ℝ) (q : ℕ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (d : ℝ) : ℂ :=
  if h : ∃ τ, At RT q chart c d τ ∧ ‖τ‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) then h.choose else 0

/-- the parameter `v = 2πi/T` at the depth `d` -/
noncomputable def vF (RT : ℝ) (q : ℕ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (d : ℝ) : ℂ := 2 * π * I / (q + tauF RT q chart c d)

/-- `pos i d`: the position of `z_{(iq+J)n}` in the chart at `J`, at the parameter of depth `d` -/
noncomputable def posF (R : Rec) (RT : ℝ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (i : ℕ) (d : ℝ) : ℂ :=
  pos R.comp (JJ R.q) (vF RT R.q chart c d) (R.z (vF RT R.q chart c d) (R.n * (i * R.q + JJ R.q)))

/-- `AJ d`: the incoming coordinate `A_J` in the chart at `J` -/
noncomputable def AJF (R : Rec) (RT : ℝ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (d : ℝ) (x : ℂ) : ℂ :=
  R.comp.Ax (JJ R.q) (vF RT R.q chart c d) x

/-- `b d = b_l(z_{(q-l)n})` -/
noncomputable def bF (R : Rec) (RT : ℝ) (chart : ℂ → ℂ) (c : ℝ → ℂ) (d : ℝ) : ℂ :=
  R.comp.b (ll R.q) (vF RT R.q chart c d) (R.z (vF RT R.q chart c d) (R.n * (R.q - ll R.q)))

section basic
variable {RT : ℝ} {q : ℕ} {chart : ℂ → ℂ} {c : ℝ → ℂ}

lemma tauF_spec {d : ℝ} (hd : d ∈ Near RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ))) :
    At RT q chart c d (tauF RT q chart c d) ∧ ‖tauF RT q chart c d‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := by
  have h : ∃ τ, At RT q chart c d τ ∧ ‖τ‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := hd.2
  classical
  rw [tauF, dif_pos h]; exact h.choose_spec

lemma tauF_eq (hi : InjOn chart {T | RT < ‖T‖}) {d : ℝ} {τ : ℂ} (h : At RT q chart c d τ) (hτ : ‖τ‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ)) :
    tauF RT q chart c d = τ := by
  have h' : ∃ τ, At RT q chart c d τ ∧ ‖τ‖ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := ⟨τ, h, hτ⟩
  classical
  rw [tauF, dif_pos h']
  exact h'.choose_spec.1.uniq hi h

lemma tauF_cont (hi : InjOn chart {T | RT < ‖T‖}) (hd : DifferentiableOn ℂ chart {T | RT < ‖T‖})
    (hc : ContinuousOn c (Ici ((q : ℝ) - 4))) :
    ContinuousOn (tauF RT q chart c) (Near RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ))) := by
  obtain ⟨τ, h1, h2⟩ := SatelliteChains.exists_tau hi hd hc ((q : ℝ) ^ (1 / 3 : ℝ))
  exact h2.congr fun d hd => tauF_eq hi (h1 d hd).1 (h1 d hd).2

lemma ne_zero_of_At (hRT : 0 ≤ RT) {d : ℝ} {τ : ℂ} (h : At RT q chart c d τ) : (q : ℂ) + τ ≠ 0 := fun h0 => by
  have := h.1; rw [h0, norm_zero] at this; linarith

lemma vF_Tq (d : ℝ) :
    Tq q (vF RT q chart c d) (tauF RT q chart c d) := by
  set τ := tauF RT q chart c d
  show (2 * π * I : ℂ) / (2 * π * I / ((q : ℂ) + τ)) = (q : ℂ) + τ
  rw [div_div_cancel₀ Complex.two_pi_I_ne_zero]

lemma vF_cont (hRT : 0 ≤ RT) (hi : InjOn chart {T | RT < ‖T‖}) (hd : DifferentiableOn ℂ chart {T | RT < ‖T‖})
    (hc : ContinuousOn c (Ici ((q : ℝ) - 4))) :
    ContinuousOn (vF RT q chart c) (Near RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ))) := by
  intro d hdN
  have h0 := tauF_cont hi hd hc d hdN
  have hne : (q : ℂ) + tauF RT q chart c d ≠ 0 := ne_zero_of_At hRT (tauF_spec hdN).1
  have h1 : ContinuousWithinAt (fun d => (2 * π * I : ℂ) / ((q : ℂ) + tauF RT q chart c d))
      (Near RT q chart c ((q : ℝ) ^ (1 / 3 : ℝ))) d := by
    apply ContinuousWithinAt.div continuousWithinAt_const (continuousWithinAt_const.add h0) hne
  unfold vF
  exact h1

lemma posF_zero (R : Rec) (d : ℝ) : posF R RT chart c 0 d = 0 := by
  rw [posF, pos, zero_mul, zero_add, ← Rec.comp_u, sub_self, zero_div]

lemma AJF_zero (R : Rec) (d : ℝ) : AJF R RT chart c d 0 = 0 := by
  rw [AJF, Comp.Ax]; exact ActualSibling20.A_self

end basic

/-- Physical parameter ray contact means exactly the critical-value ray,
not just an abstract normalized Böttcher equation. -/
theorem onRay_of {C Λ:ℝ}{X:Full C Λ}{D:UnboundedNearRoot.Cyc.Disks X.sat}
    (W:Sb X D){Φ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ){v:ℂ}{t:ℝ}
    (h:X.Y.ψ (exp v)=rayPt Φ X.n (W.ga W.q) t):W.toRec.OnRay v t:=by
  have hd:0<(Deg.d:ℝ):=by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)
  have hPow:0<(Deg.d:ℝ)^(1-X.n*t):=Real.rpow_pos_of_pos hd _
  have he:(Deg.d:ℝ)^(1-X.n*t)/(Deg.d:ℝ)=(Deg.d:ℝ)^(-(X.n*t)):=by
    rw [show (1-(X.n:ℝ)*t)=1+(-((X.n:ℝ)*t)) by ring,Real.rpow_add hd,Real.rpow_one]
    field_simp
  refine ⟨?_,?_⟩
  · change greenPotential Deg.d (X.Y.ψ (exp v)) 0=(Deg.d:ℝ)^(-(X.n*t))
    rw [h,rayPt,ParamRays.green_rayG hΦ _ hPow,he]
  · change X.Y.ψ (exp v)=logRay Deg.d Deg.hd (X.Y.ψ (exp v)) (dp (W.ga W.q) (X.n*t-1))
    rw [h,rayPt,rayG]
    have hEq:dp (W.ga W.q) (X.n*t-1)=(((Deg.d:ℝ)^(1-X.n*t):ℝ):ℂ)+2*π*I*(W.ga W.q):=by
      unfold dp;rw [show -((X.n:ℝ)*t-1)=1-X.n*t by ring]
    rw [←hEq]
    exact (hΦ.actual_critical_value (by rw [ParamRays.dp_re];exact Real.rpow_pos_of_pos hd _)).symm

end GeneralMultibrot.ActualSibling21
