/-
Private GeneralMultibrot research development.
Actual complex near-neutral return charts: algebraic removal of the
small denominator and uniformity on compact disks.
-/
module

public import GeneralMultibrot.UnboundedReturnModel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section

namespace GeneralMultibrot.UnboundedComplexTransfer

def mobius (t z : ℂ) : ℂ := (t-z)/(1-t*z)
def cayley (z : ℂ) : ℂ := (1+z)/(1-z)
def complexReturn (d : ℕ) (t z : ℂ) : ℂ := mobius (t^d) ((mobius t z)^d)
def sigmaInverse (s : ℂ) : ℂ := (1-s)/(1+s)
def returnFromSigma (d : ℕ) (s z : ℂ) : ℂ := complexReturn d (sigmaInverse s) z

def eo (d : ℕ) (v : ℂ) : ℂ × ℂ :=
  Nat.rec (1,0) (fun _ p => (p.1+v*p.2,p.2+p.1)) d
def E (d : ℕ) (v : ℂ) : ℂ := (eo d v).1
def O (d : ℕ) (v : ℂ) : ℂ := (eo d v).2

theorem E_succ (d : ℕ) (v : ℂ) : E (d+1) v=E d v+v*O d v := rfl
theorem O_succ (d : ℕ) (v : ℂ) : O (d+1) v=O d v+E d v := rfl
theorem eo_power (d : ℕ) (w : ℂ) :
    E d (w^2)+w*O d (w^2)=(1+w)^d ∧ E d (w^2)-w*O d (w^2)=(1-w)^d := by
  induction d with
  | zero => simp [E,O,eo]
  | succ d ih =>
    obtain ⟨hp,hm⟩ := ih
    constructor
    · rw [E_succ,O_succ,pow_succ (1+w) d,← hp]; ring
    · rw [E_succ,O_succ,pow_succ (1-w) d,← hm]; ring

theorem eo_origin (d : ℕ) : E d 0=1 ∧ O d 0=(d:ℂ) := by
  induction d with
  | zero => simp [E,O,eo]
  | succ d ih =>
    constructor
    · simp [E_succ,ih.1]
    · simp [O_succ,ih.1,ih.2,Nat.cast_succ]

def eod (d : ℕ) (u v : ℂ) : ℂ × ℂ :=
  Nat.rec (0,0) (fun k p => (p.1+v*p.2+O k u,p.2+p.1)) d
def ED (d : ℕ) (u v : ℂ) : ℂ := (eod d u v).1
def OD (d : ℕ) (u v : ℂ) : ℂ := (eod d u v).2

theorem ED_succ (d : ℕ) (u v : ℂ) : ED (d+1) u v=ED d u v+v*OD d u v+O d u := rfl
theorem OD_succ (d : ℕ) (u v : ℂ) : OD (d+1) u v=OD d u v+ED d u v := rfl

theorem eo_difference (d : ℕ) (u v : ℂ) :
    E d v-E d u=(v-u)*ED d u v ∧ O d v-O d u=(v-u)*OD d u v := by
  induction d with
  | zero => simp [E,O,eo,ED,OD,eod]
  | succ d ih =>
    obtain ⟨he,ho⟩ := ih
    have he' : E d v=E d u+(v-u)*ED d u v := by rw [← he]; ring
    have ho' : O d v=O d u+(v-u)*OD d u v := by rw [← ho]; ring
    constructor
    · rw [E_succ,E_succ,ED_succ,he',ho']; ring
    · rw [O_succ,O_succ,OD_succ,he',ho']; ring

theorem eod_origin (d : ℕ) :
    ED d 0 0=(d:ℂ)*((d:ℂ)-1)/2 ∧
    OD d 0 0=(d:ℂ)*((d:ℂ)-1)*((d:ℂ)-2)/6 := by
  induction d with
  | zero => norm_num [ED,OD,eod]
  | succ d ih =>
    constructor
    · rw [ED_succ,ih.1,(eo_origin d).2,Nat.cast_succ]; ring
    · rw [OD_succ,ih.1,ih.2,Nat.cast_succ]; ring

def crossSlope (d : ℕ) (u v : ℂ) : ℂ := ED d u v*O d u-E d u*OD d u v

theorem crossSlope_identity (d : ℕ) (u v : ℂ) :
    E d v*O d u-E d u*O d v=(v-u)*crossSlope d u v := by
  obtain ⟨hE,hO⟩ := eo_difference d u v
  have hE' : E d v=E d u+(v-u)*ED d u v := by rw [← hE]; ring
  have hO' : O d v=O d u+(v-u)*OD d u v := by rw [← hO]; ring
  unfold crossSlope
  rw [hE',hO']
  ring

theorem crossSlope_origin (d : ℕ) : crossSlope d 0 0=(d:ℂ)*((d:ℂ)^2-1)/3 := by
  unfold crossSlope
  rw [(eo_origin d).1,(eo_origin d).2,(eod_origin d).1,(eod_origin d).2]
  ring

theorem cayley_denom_ne {z : ℂ} (hz : ‖z‖<1) : 1-z≠0 := by
  intro h
  have he : z=1 := (sub_eq_zero.1 h).symm
  rw [he,norm_one] at hz
  exact lt_irrefl _ hz

theorem cayley_add_one {z : ℂ} (hz : 1-z≠0) : cayley z+1=2/(1-z) := by
  unfold cayley
  field_simp
  ring

theorem cayley_sub_one {z : ℂ} (hz : 1-z≠0) : cayley z-1=2*z/(1-z) := by
  unfold cayley
  field_simp
  ring

def mixedDen (d : ℕ) (b z : ℂ) : ℂ :=
  cayley z * E d b * O d (b*(cayley z)^2)+O d b*E d (b*(cayley z)^2)

def mixedNum (d : ℕ) (b z : ℂ) : ℂ :=
  cayley z * E d b * O d (b*(cayley z)^2)-O d b*E d (b*(cayley z)^2)

def regularized (d : ℕ) (b z : ℂ) : ℂ :=
  -(1+z)*((cayley z)^2-1)*crossSlope d b (b*(cayley z)^2)/mixedDen d b z

theorem mixedDen_origin (d : ℕ) (z : ℂ) : mixedDen d 0 z=(d:ℂ)*(cayley z+1) := by
  unfold mixedDen
  rw [zero_mul,(eo_origin d).1,(eo_origin d).2]
  ring

theorem mixedDen_origin_ne {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : 1-z≠0) :
    mixedDen d 0 z≠0 := by
  rw [mixedDen_origin,cayley_add_one hz]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.ne_of_gt hd)) (div_ne_zero (by norm_num) hz)

theorem regularized_origin {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : 1-z≠0) :
    regularized d 0 z=-(2*((d:ℂ)^2-1)/3)*z*cayley z := by
  unfold regularized
  rw [zero_mul,crossSlope_origin,mixedDen_origin]
  have hD : (d:ℂ)≠0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hd)
  have hU : cayley z+1≠0 := by rw [cayley_add_one hz]; exact div_ne_zero (by norm_num) hz
  have he : (1+z)*(cayley z-1)=2*z*cayley z := by
    rw [cayley_sub_one hz]
    unfold cayley
    ring
  have hs : (cayley z)^2-1=(cayley z-1)*(cayley z+1) := by ring
  rw [hs]
  have heq : -(1+z)*((cayley z-1)*(cayley z+1))*((d:ℂ)*((d:ℂ)^2-1)/3)/((d:ℂ)*(cayley z+1)) =
      -((1+z)*(cayley z-1))*(((d:ℂ)^2-1)/3) := by
    field_simp [hD,hU]
  rw [heq,he]
  ring

theorem mobius_sigma_chart {s z : ℂ} (hs : 1+s≠0) (hz : 1-z≠0)
    (hU : 1+s*cayley z≠0) :
    mobius (sigmaInverse s) z=(1-s*cayley z)/(1+s*cayley z) := by
  have he : 1-sigmaInverse s*z=(1-z)*(1+s*cayley z)/(1+s) := by
    unfold sigmaInverse cayley
    field_simp
    ring
  have hden : 1-sigmaInverse s*z≠0 := by rw [he]; exact div_ne_zero (mul_ne_zero hz hU) hs
  unfold mobius
  rw [he]
  unfold sigmaInverse cayley at *
  field_simp
  ring

theorem returnFromSigma_mixed {d : ℕ} {s z : ℂ} (hs0 : s≠0) (hs : 1+s≠0)
    (hz : 1-z≠0) (hU : 1+s*cayley z≠0) (hM : mixedDen d (s^2) z≠0) :
    returnFromSigma d s z=mixedNum d (s^2) z/mixedDen d (s^2) z := by
  let u := cayley z
  let b := s^2
  let v := b*u^2
  have hv : (s*u)^2=v := by unfold v b; ring
  obtain ⟨hE,hO⟩ := eo_power d s
  obtain ⟨hEv,hOv⟩ := eo_power d (s*u)
  rw [hv] at hEv hOv
  have hq : (sigmaInverse s)^d=(E d b-s*O d b)/(E d b+s*O d b) := by
    unfold sigmaInverse b
    rw [div_pow,← hE,← hO]
  have hp : ((mobius (sigmaInverse s) z)^d)=(E d v-s*u*O d v)/(E d v+s*u*O d v) := by
    rw [mobius_sigma_chart hs hz hU,div_pow]
    change (1-s*u)^d/(1+s*u)^d = _
    rw [← hEv,← hOv]
  have hA : E d b+s*O d b≠0 := by unfold b; rw [hE]; exact pow_ne_zero _ hs
  have hB : E d v+s*u*O d v≠0 := by rw [hEv]; exact pow_ne_zero _ hU
  have hM' : u*E d b*O d v+O d b*E d v≠0 := hM
  have hden : 1-((E d b-s*O d b)/(E d b+s*O d b))*((E d v-s*u*O d v)/(E d v+s*u*O d v)) =
      2*s*(u*E d b*O d v+O d b*E d v)/((E d b+s*O d b)*(E d v+s*u*O d v)) := by
    field_simp [hA,hB]
    ring
  unfold returnFromSigma complexReturn
  change ((sigmaInverse s)^d-((mobius (sigmaInverse s) z)^d))/(1-(sigmaInverse s)^d*((mobius (sigmaInverse s) z)^d)) = _
  rw [hq,hp,hden]
  change ((E d b-s*O d b)/(E d b+s*O d b)-(E d v-s*u*O d v)/(E d v+s*u*O d v)) /
    (2*s*(u*E d b*O d v+O d b*E d v)/((E d b+s*O d b)*(E d v+s*u*O d v))) =
    (u*E d b*O d v-O d b*E d v)/(u*E d b*O d v+O d b*E d v)
  field_simp [hA,hB,hM',hs0]
  ring

/-- Exact removal of the neutral degeneration, before taking a limit. -/
theorem returnFromSigma_regularized {d : ℕ} {s z : ℂ} (hs0 : s≠0) (hs : 1+s≠0)
    (hz : 1-z≠0) (hU : 1+s*cayley z≠0) (hM : mixedDen d (s^2) z≠0) :
    returnFromSigma d s z-z=s^2*regularized d (s^2) z := by
  rw [returnFromSigma_mixed hs0 hs hz hU hM]
  let u := cayley z
  let b := s^2
  let v := b*u^2
  have hU' : (1-z)*u=1+z := by unfold u cayley; field_simp
  have hNum : mixedNum d b z-z*mixedDen d b z =
      -(1+z)*b*(u^2-1)*crossSlope d b v := by
    change u*E d b*O d v-O d b*E d v-z*(u*E d b*O d v+O d b*E d v)=_
    have hcross := crossSlope_identity d b v
    have hdiff : v-b=b*(u^2-1) := by unfold v; ring
    rw [hdiff] at hcross
    linear_combination E d b*O d v*hU'-(1+z)*hcross
  unfold regularized
  change mixedNum d b z/mixedDen d b z-z=b*(-(1+z)*(u^2-1)*crossSlope d b v/mixedDen d b z)
  have hM' : mixedDen d b z≠0 := hM
  calc
    mixedNum d b z/mixedDen d b z-z=(mixedNum d b z-z*mixedDen d b z)/mixedDen d b z := by field_simp [hM']
    _ = _ := by rw [hNum]; ring

theorem eo_continuous (d : ℕ) : Continuous (E d) ∧ Continuous (O d) := by
  induction d with
  | zero =>
    constructor
    · change Continuous (fun _ : ℂ => (1:ℂ)); fun_prop
    · change Continuous (fun _ : ℂ => (0:ℂ)); fun_prop
  | succ d ih =>
    constructor
    · have heq : E (d+1) = (fun v => E d v+v*O d v) := funext (E_succ d)
      rw [heq]
      have he := ih.1
      have ho := ih.2
      fun_prop
    · have heq : O (d+1) = (fun v => O d v+E d v) := funext (O_succ d)
      rw [heq]
      have he := ih.1
      have ho := ih.2
      fun_prop

@[fun_prop] theorem E_continuous (d : ℕ) : Continuous (E d) := (eo_continuous d).1
@[fun_prop] theorem O_continuous (d : ℕ) : Continuous (O d) := (eo_continuous d).2

theorem eod_continuous (d : ℕ) :
    Continuous (fun p : ℂ × ℂ => ED d p.1 p.2) ∧ Continuous (fun p : ℂ × ℂ => OD d p.1 p.2) := by
  induction d with
  | zero =>
    constructor
    · change Continuous (fun _ : ℂ × ℂ => (0:ℂ)); fun_prop
    · change Continuous (fun _ : ℂ × ℂ => (0:ℂ)); fun_prop
  | succ d ih =>
    have hE : (fun p : ℂ × ℂ => ED (d+1) p.1 p.2) = (fun p => ED d p.1 p.2+p.2*OD d p.1 p.2+O d p.1) := by funext p; exact ED_succ d p.1 p.2
    have hO : (fun p : ℂ × ℂ => OD (d+1) p.1 p.2) = (fun p => OD d p.1 p.2+ED d p.1 p.2) := by funext p; exact OD_succ d p.1 p.2
    constructor
    · rw [hE]
      have he := ih.1
      have ho := ih.2
      fun_prop
    · rw [hO]
      have he := ih.1
      have ho := ih.2
      fun_prop

@[fun_prop] theorem ED_continuous (d : ℕ) : Continuous (fun p : ℂ × ℂ => ED d p.1 p.2) := (eod_continuous d).1
@[fun_prop] theorem OD_continuous (d : ℕ) : Continuous (fun p : ℂ × ℂ => OD d p.1 p.2) := (eod_continuous d).2

@[fun_prop] theorem crossSlope_continuous (d : ℕ) : Continuous (fun p : ℂ × ℂ => crossSlope d p.1 p.2) := by
  unfold crossSlope
  fun_prop

@[fun_prop] theorem cayley_continuousAt {z : ℂ} (hz : 1-z≠0) : ContinuousAt cayley z := by
  unfold cayley
  fun_prop

def vectorField (d : ℕ) (z : ℂ) : ℂ := -(2*((d:ℂ)^2-1)/3)*z*cayley z

@[fun_prop] theorem vectorField_continuousAt {d : ℕ} {z : ℂ} (hz : 1-z≠0) :
    ContinuousAt (vectorField d) z := by
  unfold vectorField
  fun_prop

@[fun_prop] theorem mixedDen_continuousAt {d : ℕ} {p : ℂ × ℂ} (hz : 1-p.2≠0) :
    ContinuousAt (fun q : ℂ × ℂ => mixedDen d q.1 q.2) p := by
  unfold mixedDen
  fun_prop

@[fun_prop] theorem regularized_continuousAt {d : ℕ} {p : ℂ × ℂ}
    (hz : 1-p.2≠0) (hM : mixedDen d p.1 p.2≠0) :
    ContinuousAt (fun q : ℂ × ℂ => regularized d q.1 q.2) p := by
  unfold regularized
  have hM' := mixedDen_continuousAt (d:=d) hz
  fun_prop

open Filter Topology in
/-- Uniform complex normalized return limit, including complex perturbation
of the critical scale, on every fixed closed disk inside the unit disk.
All denominators are certified nonzero on a common neighborhood via
compactness, rather than assumed as pointwise hypotheses. -/
theorem returnFromSigma_uniform_limit {d : ℕ} (hd : 0 < d) {R ε : ℝ} (hR : R<1) (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ s : ℂ, 0<‖s‖ → ‖s‖<δ → ∀ z : ℂ, ‖z‖≤R →
      ‖(returnFromSigma d s z-z)/(s^2)-vectorField d z‖<ε := by
  let K := Metric.closedBall (0:ℂ) R
  have hK : IsCompact K := isCompact_closedBall _ _
  let P := fun s z : ℂ => 1+s≠0 ∧ 1-z≠0 ∧ 1+s*cayley z≠0 ∧ mixedDen d (s^2) z≠0 ∧
      ‖regularized d (s^2) z-vectorField d z‖<ε
  have hall : ∀ z ∈ K, ∀ᶠ p : ℂ × ℂ in 𝓝 ((0:ℂ),z), P p.1 p.2 := by
    intro z hzK
    have hzN : ‖z‖ ≤ R := by simpa [K,Metric.mem_closedBall,dist_zero_right] using hzK
    have hz : 1-z≠0 := cayley_denom_ne (lt_of_le_of_lt hzN hR)
    have hM : mixedDen d 0 z≠0 := mixedDen_origin_ne hd hz
    have h1 : ContinuousAt (fun p : ℂ × ℂ => 1+p.1) (0,z) := by fun_prop
    have h2 : ContinuousAt (fun p : ℂ × ℂ => 1-p.2) (0,z) := by fun_prop
    have h3 : ContinuousAt (fun p : ℂ × ℂ => 1+p.1*cayley p.2) (0,z) := by fun_prop
    have h4 : ContinuousAt (fun p : ℂ × ℂ => mixedDen d (p.1^2) p.2) (0,z) := by
      have hc := mixedDen_continuousAt (d:=d) (p:=((0:ℂ),z)) hz
      have hp : ContinuousAt (fun p : ℂ × ℂ => (p.1^2,p.2)) (0,z) := by fun_prop
      exact hc.comp_of_eq hp (by simp)
    have h5 : ContinuousAt (fun p : ℂ × ℂ => regularized d (p.1^2) p.2) (0,z) := by
      have hc := regularized_continuousAt (d:=d) (p:=((0:ℂ),z)) hz hM
      have hp : ContinuousAt (fun p : ℂ × ℂ => (p.1^2,p.2)) (0,z) := by fun_prop
      exact hc.comp_of_eq hp (by simp)
    have hcV : ContinuousAt (fun p : ℂ × ℂ => vectorField d p.2) (0,z) := by fun_prop
    have hcN : ContinuousAt (fun p : ℂ × ℂ => ‖regularized d (p.1^2) p.2-vectorField d p.2‖) (0,z) := by fun_prop
    have he0 : ‖regularized d ((0:ℂ)^2) z-vectorField d z‖=0 := by
      rw [zero_pow (by norm_num : (2:ℕ)≠0),regularized_origin hd hz]
      simp [vectorField]
    have hE : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0:ℂ),z), ‖regularized d (p.1^2) p.2-vectorField d p.2‖<ε :=
      hcN.eventually_lt continuousAt_const (by simpa only [he0] using hε)
    have h1' := h1.eventually_ne (show 1+(0:ℂ)≠0 by norm_num)
    have h2' := h2.eventually_ne hz
    have h3' := h3.eventually_ne (show 1+(0:ℂ)*cayley z≠0 by norm_num)
    have h4' := h4.eventually_ne (show mixedDen d ((0:ℂ)^2) z≠0 by simpa using hM)
    filter_upwards [h1',h2',h3',h4',hE] with p hp1 hp2 hp3 hp4 hp5
    exact ⟨hp1,hp2,hp3,hp4,hp5⟩
  have H := hK.eventually_forall_of_forall_eventually hall
  obtain ⟨δ,hδ,Hδ⟩ := Metric.eventually_nhds_iff.mp H
  refine ⟨δ,hδ,?_⟩
  intro s hs0 hsδ z hz
  have hsne : s≠0 := norm_pos_iff.1 hs0
  have hzK : z∈K := by simpa [K,Metric.mem_closedBall,dist_zero_right] using hz
  obtain ⟨h1,h2,h3,h4,h5⟩ := Hδ (by simpa [dist_zero_right] using hsδ) z hzK
  rw [returnFromSigma_regularized hsne h1 h2 h3 h4]
  rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hsne)]
  exact h5

theorem sigmaInverse_ofReal {t : ℝ} (ht0 : 0≤t) (ht1 : t<1) :
    sigmaInverse (UnboundedReturnModel.sigma t : ℂ) = (t:ℂ) := by
  have hs := UnboundedReturnModel.sigma_pos ht0 ht1
  have hreal : (1-UnboundedReturnModel.sigma t)/(1+UnboundedReturnModel.sigma t)=t := by
    unfold UnboundedReturnModel.sigma at *
    field_simp
    ring
  unfold sigmaInverse
  exact_mod_cast hreal

theorem field_norm_bound {R : ℝ} (hR0 : 0≤R) (hR : R<1) {z : ℂ} (hz : ‖z‖≤R) :
    ‖z*cayley z‖ ≤ (1+R)^2/(1-R) := by
  have hden : 0<1-R := by linarith
  have hden' : 1-R≤‖1-z‖ := by
    have h := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at h
    linarith
  have hnorm : ‖1+z‖≤1+R := by
    have h := norm_add_le (1:ℂ) z
    rw [norm_one] at h
    linarith
  have hU : ‖cayley z‖≤(1+R)/(1-R) := by
    unfold cayley
    rw [norm_div]
    exact le_trans (div_le_div_of_nonneg_left (norm_nonneg _) hden hden')
      (div_le_div_of_nonneg_right hnorm hden.le)
  rw [norm_mul]
  have hh := mul_le_mul (show ‖z‖≤1+R by linarith) hU (norm_nonneg _) (by linarith : 0≤1+R)
  convert hh using 1
  ring

/-- Uniform physical multiplier normalization of the actual degree-d
complex return on compact subsets of the disk. The multiplier is the
derivative of the checked real return map, not a free parameter. -/
theorem complexReturn_physical_uniform_limit {d : ℕ} (hd : 2≤d) {R ε : ℝ}
    (hR0 : 0≤R) (hR : R<1) (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, 0≤t → t<1 → (UnboundedReturnModel.sigma t)^2<δ →
      ∀ z : ℂ, ‖z‖≤R →
      ‖(complexReturn d (t:ℂ) z-z)/((deriv (UnboundedReturnModel.returnMap d t) 0-1 : ℝ):ℂ)-z*cayley z‖<ε := by
  have hdp : 0<d := by omega
  let c := UnboundedReturnModel.driftRate d
  have hc : 0<c := by
    have hD : (2:ℝ)≤(d:ℝ) := by exact_mod_cast hd
    unfold c UnboundedReturnModel.driftRate
    nlinarith
  let M := (1+R)^2/(1-R)
  have hM : 0<M := by unfold M; positivity
  let η := min (c/2) (ε*c/(8*M))
  have hη : 0<η := by unfold η; positivity
  obtain ⟨δ0,hδ0,H0⟩ := UnboundedReturnModel.neutralLambda_slope_limit hdp η hη
  obtain ⟨δ1,hδ1,H1⟩ := returnFromSigma_uniform_limit hdp hR (show 0<ε*c/8 by positivity)
  refine ⟨min δ0 (δ1^2),by positivity,?_⟩
  intro t ht0 ht1 hsmall z hz
  let s := UnboundedReturnModel.sigma t
  let b := s^2
  let lam := 1-deriv (UnboundedReturnModel.returnMap d t) 0
  let a := lam/b
  let V := z*cayley z
  have hs : 0<s := UnboundedReturnModel.sigma_pos ht0 ht1
  have hb : 0<b := sq_pos_of_pos hs
  have hb0 : b<δ0 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hb1 : b<δ1^2 := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hs1 : s<δ1 := by nlinarith [sq_nonneg (s-δ1)]
  have hlam : lam=UnboundedReturnModel.neutralLambda d b := UnboundedReturnModel.returnMap_multiplier_sigma hdp ht0 ht1
  have hcoef : |a-c|<η := by unfold a; rw [hlam]; exact H0 b hb hb0
  have ha : c/2<a := by
    have hηc : η≤c/2 := min_le_left _ _
    linarith [(abs_lt.mp hcoef).1]
  have ha0 : 0<a := lt_trans (by positivity) ha
  have hlam0 : 0<lam := by
    have hh := (lt_div_iff₀ hb).1 ha0
    simpa using hh
  have hss0 : 0<‖(s:ℂ)‖ := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] using hs
  have hss1 : ‖(s:ℂ)‖<δ1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] using hs1
  have hN := H1 (s:ℂ) hss0 hss1 z hz
  have htEq : sigmaInverse (s:ℂ)=(t:ℂ) := sigmaInverse_ofReal ht0 ht1
  have hcEq : ((c:ℝ):ℂ)=2*((d:ℂ)^2-1)/3 := by unfold c UnboundedReturnModel.driftRate; push_cast; ring
  unfold returnFromSigma at hN
  rw [htEq,← Complex.ofReal_pow] at hN
  change ‖(complexReturn d (t:ℂ) z-z)/(b:ℂ)-vectorField d z‖<ε*c/8 at hN
  have hvEq : vectorField d z=-(c:ℂ)*V := by unfold vectorField V; rw [hcEq]; ring
  rw [hvEq] at hN
  have hval : ‖V‖≤M := field_norm_bound hR0 hR hz
  have hpert : ‖((a:ℂ)-(c:ℂ))*V‖< ε*c/8 := by
    rw [← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hηM : η≤ε*c/(8*M) := min_le_right _ _
    have hmul : |a-c| * M < η*M := mul_lt_mul_of_pos_right hcoef hM
    have hmul2 : η*M≤ε*c/8 := by
      have hh := (le_div_iff₀ (show 0<8*M by positivity)).1 hηM
      nlinarith only [hh]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hval (abs_nonneg _)) (lt_of_lt_of_le hmul hmul2)
  let X := complexReturn d (t:ℂ) z-z
  have hsplit : ‖X/(b:ℂ)+(a:ℂ)*V‖<ε*c/4 := by
    have he : X/(b:ℂ)+(a:ℂ)*V=(X/(b:ℂ)-(-(c:ℂ)*V))+((a:ℂ)-(c:ℂ))*V := by ring
    rw [he]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith only [hN,hpert])
  have haEq : (a:ℂ)=(lam:ℂ)/(b:ℂ) := by unfold a; rw [Complex.ofReal_div]
  have hzne : (lam:ℂ)≠0 := Complex.ofReal_ne_zero.2 hlam0.ne'
  have hbne : (b:ℂ)≠0 := Complex.ofReal_ne_zero.2 hb.ne'
  have hane : (a:ℂ)≠0 := Complex.ofReal_ne_zero.2 ha0.ne'
  have heq : X/(-(lam:ℂ))-V=-(X/(b:ℂ)+(a:ℂ)*V)/(a:ℂ) := by
    rw [haEq]
    field_simp [hzne,hbne]
    ring
  change ‖X/((deriv (UnboundedReturnModel.returnMap d t) 0-1 : ℝ):ℂ)-V‖<ε
  have heq' : ((deriv (UnboundedReturnModel.returnMap d t) 0-1 : ℝ):ℂ)=-(lam:ℂ) := by unfold lam; push_cast; ring
  rw [heq',heq,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha0]
  apply (div_lt_iff₀ ha0).2
  nlinarith [mul_pos hε (show 0<a-c/2 by linarith),hsplit]

end GeneralMultibrot.UnboundedComplexTransfer
