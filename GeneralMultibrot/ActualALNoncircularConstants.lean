/- AL/DL parameter order. All multiplicative S4 costs use the
bounded relative local degree, so θ, λ, ε and the outer visit
count and pruning horizon are fixed BEFORE the lag. Only the
finite additive light/corner/rotation census is paid AFTER the
lag is fixed. The scalar escape lemma is conditional on the
actual Base/Cover; no physical field is presumed solved.
Source-only recovery. -/
module
public import GeneralMultibrot.ActualALSelectionLossConstants
public import GeneralMultibrot.ActualALBoundedLagLightBudget
public import GeneralMultibrot.ActualALUniformEscapeBudget
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
open GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.ActualALUniformEscapeBudget GeneralMultibrot.ActualALSelectionLossConstants
open GeneralMultibrot.ActualALBoundedLagLightBudget
namespace GeneralMultibrot.ActualALNoncircularConstants
set_option autoImplicit false
set_option maxHeartbeats 1800000

def localCost (d b:ℕ):ℝ:=32*(d:ℝ)*(b:ℝ)*(d:ℝ)^(10*b)
def wideFraction(d:ℕ):ℝ:=1/(16*(d:ℝ))

structure Parameters (d b:ℕ)(δ:ℝ) where
  θ:ℝ
  «λ»:ℝ
  ε:ℝ
  θpos:0<θ
  θle:θ≤1
  «λpos»:0<«λ»
  «λle»:«λ»≤1/16
  εpos:0<ε
  εsmall:8*ε≤«λ»*wideFraction d
  localLoss:2*(b:ℝ)^2*(7*«λ»+4*«λ»/θ+θ*localCost d b)≤δ
  r:ℕ
  rpos:0<r
  outerRatio:(14*(b:ℝ))/(r:ℝ)≤ε
  S:ℕ
  horizon:r+10*b+258*b^2≤S
  C:ℝ
  Cpos:0<C
  lag:ℕ
  lagpos:0<lag
  lagBig:8*d≤lag
  lagEscape:4*C/ε≤lag

/-- Choose only the local costs and true escape horizon before
the lag; no additive finite-time upper bound influences C. -/
theorem actual_choose_parameters (d b:ℕ)(hd:2≤d)(hb:2≤b)
    (T:ℕ→ℕ→ℕ→ℕ→ℕ){δ:ℝ}(hδ:0<δ)(hδ':δ<1/8):
    ∃P:Parameters d b δ,
      ∀s≤P.S,∀(p:ℕ)[NeZero p],∀K Wout:ℝ,
        P.lag≤p→0<K→Wout≤K→4*P.C/P.ε≤K→
        ∀B:Base p s (d^s) 1 (2*K) Wout 53,∀V:Cover B (T s),
        (∀ell,B.sTgt (B.seg ell (B.slen ell-1))=none)→
        B.μ.real univ≤P.ε*(p:ℝ)*K:=by
  obtain ⟨θ,«λ»,hθ,hθ',hLambdaArg,hLambdaArg',hLocal⟩:=actual_local_loss_constants (show 0<b by omega)
    (show 0≤localCost d b by unfold localCost;positivity) hδ hδ'
  have ha:0<wideFraction d:=by unfold wideFraction;positivity
  let ε:=«λ»*wideFraction d/8
  have hε:0<ε:=by dsimp[ε];positivity
  have hεsmall:8*ε≤«λ»*wideFraction d:=by dsimp[ε];linarith
  obtain ⟨r₀,hr₀⟩:=exists_nat_ge ((14*(b:ℝ))/ε)
  let r:=r₀+1
  have hr:0<r:=by dsimp[r];omega
  have hrR:0<(r:ℝ):=by exact_mod_cast hr
  have hRatio:(14*(b:ℝ))/(r:ℝ)≤ε:=by
    apply (div_le_iff₀ hrR).2
    have hh:14*(b:ℝ)≤(r₀:ℝ)*ε:=(div_le_iff₀ hε).1 hr₀
    have hR:(r₀:ℝ)≤r:=by dsimp[r];exact_mod_cast Nat.le_succ r₀
    exact hh.trans (by simpa[mul_comm] using mul_le_mul_of_nonneg_right hR hε.le)
  let S:=r+10*b+258*b^2+1
  obtain ⟨C,hC,L,hL,hZ,hBudget⟩:=actual_uniform_lag_cut d S (show 0<d by omega) T hε
  let lag:=max L (8*d)
  have hLag:L≤lag:=le_max_left _ _
  have hLagpos:0<lag:=hL.trans_le hLag
  have hBig:8*d≤lag:=le_max_right _ _
  have hEsc:4*C/ε≤(lag:ℝ):=hZ.trans (by exact_mod_cast hLag)
  refine ⟨⟨θ,«λ»,ε,hθ,hθ',hLambdaArg,hLambdaArg',hε,hεsmall,hLocal,r,hr,hRatio,S,by dsimp[S];omega,
    C,hC,lag,hLagpos,hBig,hEsc⟩,?_⟩
  intro s hs p hp K Wout hpL hK hW hKC B V hEscape
  letI:NeZero p:=hp
  exact hBudget s hs p K Wout (hLag.trans hpL) hK hW hKC B V hEscape

/-- Fixed-lag finite budgets; their dependence on just the chosen
fixed lag is completely harmless for an absolute record cutoff. -/
def lagPeriodBound {d b:ℕ}{δ:ℝ}(P:Parameters d b δ):ℕ:=b^P.lag
def additiveDegree {d b:ℕ}{δ:ℝ}(P:Parameters d b δ):ℕ:=d^(P.S*lagPeriodBound P)
def additiveCorner {d b:ℕ}{δ:ℝ}(P:Parameters d b δ):ℝ:=84*(lagPeriodBound P:ℝ)*(additiveDegree P:ℝ)
def additiveLight {d b:ℕ}{δ:ℝ}(P:Parameters d b δ):ℝ:=(additiveLightBudget d b P.S P.lag).toReal

/-- Choose width cutoff last, after the lag-dependent additive
costs have been fixed. Each of these inequalities is independent
of the unbounded absolute record index. -/
theorem actual_last_width_cut {d b:ℕ}(hd:2≤d)(hb:2≤b){δ:ℝ}(hδ:0<δ)
    (P:Parameters d b δ):
    ∃K₀:ℝ,0<K₀∧∀K≥K₀,
      0<K∧4*P.C/P.ε≤K∧424*(d:ℝ)≤K∧
      additiveLight P≤P.ε*K∧
      additiveCorner P≤P.«λ»*wideFraction d*K∧
      (b:ℝ)^2*((additiveDegree P:ℝ)/2)≤wideFraction d*K/4∧
      6/δ≤wideFraction d*K/(2*(b:ℝ)^2):=by
  have ha:0<wideFraction d:=by unfold wideFraction;positivity
  have hbR:0<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
  let a:=wideFraction d
  have hCp:=P.Cpos
  have hεp:=P.εpos
  have hLpos:=P.«λpos»
  let B₁:=4*P.C/P.ε
  let B₂:=424*(d:ℝ)
  let B₃:=additiveLight P/P.ε
  let B₄:=additiveCorner P/(P.«λ»*a)
  let B₅:=2*(b:ℝ)^2*(additiveDegree P:ℝ)/a
  let B₆:=12*(b:ℝ)^2/(a*δ)
  let K₀:=1+B₁+B₂+B₃+B₄+B₅+B₆
  have h₁:0≤B₁:=by dsimp[B₁];positivity
  have h₂:0≤B₂:=by positivity
  have h₃:0≤B₃:=by dsimp[B₃,additiveLight];positivity
  have h₄:0≤B₄:=by dsimp[B₄,additiveCorner,a];positivity
  have h₅:0≤B₅:=by dsimp[B₅,a];positivity
  have h₆:0≤B₆:=by dsimp[B₆,a];positivity
  have h0:0<K₀:=by dsimp[K₀];linarith
  refine ⟨K₀,h0,?_⟩
  intro K hK
  have hK':0<K:=h0.trans_le hK
  have hk₁:B₁≤K:=by dsimp[K₀] at hK;linarith
  have hk₂:B₂≤K:=by dsimp[K₀] at hK;linarith
  have hk₃:B₃≤K:=by dsimp[K₀] at hK;linarith
  have hk₄:B₄≤K:=by dsimp[K₀] at hK;linarith
  have hk₅:B₅≤K:=by dsimp[K₀] at hK;linarith
  have hk₆:B₆≤K:=by dsimp[K₀] at hK;linarith
  refine ⟨hK',hk₁,hk₂,?_,?_,?_,?_⟩
  · exact (div_le_iff₀ P.εpos).1 hk₃ |>.trans_eq (mul_comm _ _)
  · have hh:0<P.«λ»*a:=mul_pos P.«λpos» ha
    have he: additiveCorner P≤K*(P.«λ»*a):=(div_le_iff₀ hh).1 hk₄
    simpa [a,mul_comm,mul_left_comm,mul_assoc] using he
  · have hh:2*(b:ℝ)^2*(additiveDegree P:ℝ)≤K*a:=(div_le_iff₀ ha).1 hk₅
    nlinarith only[hh]
  · have had:0<a*δ:=mul_pos ha hδ
    have hh:12*(b:ℝ)^2≤K*(a*δ):=(div_le_iff₀ had).1 hk₆
    apply (le_div_iff₀ (by positivity:0<2*(b:ℝ)^2)).2
    apply le_of_mul_le_mul_right _ hδ
    field_simp [hδ.ne']
    nlinarith only[hh]

end GeneralMultibrot.ActualALNoncircularConstants
