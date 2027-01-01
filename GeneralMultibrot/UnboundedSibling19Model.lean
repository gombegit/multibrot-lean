/- Local analytic multiplier and true global conformal disk coordinates
are kept distinct in Section 19.1 (the degree-d center ramification).
Only the genuine center seed and the physical disk-motion fields are
inputs; nearby moving rays are the actual canonical log-Böttcher map. -/
module
public import GeneralMultibrot.UnboundedActualSiblingFam
public import GeneralMultibrot.UnboundedPortraitEntry
public import GeneralMultibrot.UnboundedSiblingPassage
public import GeneralMultibrot.UnboundedActualSiblingCenterSeed
public import GeneralMultibrot.CenterContactUniqueness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling19
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ParamRays (Full dp Bot Par Wk dp_re dp_mul dp_add_int dp_cont)
open GeneralMultibrot.UnboundedNearRoot
open GeneralMultibrot.UnboundedNearRoot.Cyc (Disks InjDisks HasGreen sJ diskRad Entry MovSeq)
open GeneralMultibrot.Visits (rad br uu ee nx)
open GeneralMultibrot.SatelliteChains (UU ll JJ)
open GeneralMultibrot.SibP
open GeneralMultibrot.UnboundedSiblingAnglesGeneral
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.UnboundedActualSiblingCenterSeed (φ)
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualLogRayLocalAnalytic GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.ElementarySchottkyConsequences
variable [Deg:CuspDegree]
variable {C Λ:ℝ}
set_option maxHeartbeats 2800000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

structure Sb (X:Full C Λ) (D:Disks X.sat) extends ActualSiblingFam.Data X where
  diskP : ℂ→ℂ→ℂ
  disk_diff : ∀ ζ:ℂ,0<ζ.re→DifferentiableOn ℂ (fun w=>diskP w ζ) (ball 0 1)
  disk_radial : ∀ J:ℝ,0<J→(sJ J).re<Λ→∀ ζ:ℂ,0<ζ.re→
    diskP (diskRad J) ζ=logRay Deg.d Deg.hd (X.Y.ψ (Real.exp (-1/J))) ζ
  disk_esc : ∀ ζ:ℂ,0<ζ.re→∀i,∀w∈ball (0:ℂ) 1,diskP w ζ≠D.W i w ∧ diskP w ζ≠D.B i w
  -- Actual center, left endpoint and all selected literal digit words.
  center_param : X.Y.ψ 0=D.W 1 0
  disk_center_actual : ∀ ζ:ℂ,0<ζ.re→diskP 0 ζ=logRay Deg.d Deg.hd (X.Y.ψ 0) ζ
  mark : MarkedPhaseFamily Deg.d X.n (X.Y.ψ 0)
  contact : mark.H 1 1∈phaseContacts Deg.d (X.Y.ψ 0) X.n 1
  alphaLand : theta Deg.d X.n A∈landingAngles Deg.d Deg.hd (X.Y.ψ 0) (mark.H 1 1)
  phiLand : ∀ j∈Icc (1:ℕ) q,
    gam Deg.d X.n A B q j∈landingAngles Deg.d Deg.hd (X.Y.ψ 0) (mark.H 1 (phaseAngle (φ Deg.d q j)))
  portraitLand : ∀ i,X.θ i∈landingAngles Deg.d Deg.hd (X.Y.ψ 0) (D.B i 0)

namespace Sb
variable {X:Full C Λ}{D:Disks X.sat}(W:Sb X D)

abbrev ga(d:ℕ):ℝ:=gam Deg.d X.n W.A W.B W.q d
noncomputable def th0:ℝ:=theta Deg.d X.n W.A
noncomputable def yz(d:ℕ)(s:ℝ):ℂ:=dp (W.ga d) (X.n*(d+s)-1)
noncomputable def P(_W:Sb X D)(μ ζ:ℂ):ℂ:=logRay Deg.d Deg.hd (X.Y.ψ μ) ζ
noncomputable def y(d:ℕ)(s:ℝ)(μ:ℂ):ℂ:=W.P μ (W.yz d s)
noncomputable def toRec : Rec:= W.toData.toRec
lemma yz_re(d:ℕ)(s:ℝ):0<(W.yz d s).re:=by rw [yz,dp_re];exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)) _
include W
lemma G_zero {v:ℂ}(hv:‖v‖<rad Λ)(hre:v.re<0):X.G v 0=0:=by
  obtain ⟨Φ,a,β,_,hw⟩:=W.wake
  have h1:X.Y.ψ (exp v)∈multibrotSet Deg.d:=hw.sub ⟨exp v,by rw [mem_ball_zero_iff,norm_exp,Real.exp_lt_one_iff];exact hre,rfl⟩
  exact ((X.bot v hv).lim 0).eq_zero h1

lemma ga_shift {d m:ℕ}(hm:m≤d)(hd:d≤W.q):∃ l:ℤ,(Deg.d:ℝ)^(X.n*m)*W.ga d=W.ga (d-m)+l:=by
  induction m with
  | zero=>exact ⟨0,by simp⟩
  | succ m ih=>
    obtain ⟨l,hl⟩:=ih (by omega)
    have h1:=gam_succ Deg.hd X.Y.n_pos W.A W.B (q:=W.q) (j:=d-(m+1)) (by omega)
    rw [show d-(m+1)+1=d-m by omega] at h1
    have h2:(Deg.d:ℝ)^X.n*W.ga (d-m)=W.ga (d-(m+1))+W.A:=by
      change (Deg.d:ℝ)^X.n*gam Deg.d X.n W.A W.B W.q (d-m)=gam Deg.d X.n W.A W.B W.q (d-(m+1))+W.A
      rw [h1]
      have hd0:(Deg.d:ℝ)≠0:=by exact_mod_cast (show Deg.d≠0 by have:=Deg.hd;omega)
      field_simp [hd0]
      ring
    refine ⟨W.A+(Deg.d:ℤ)^X.n*l,?_⟩
    rw [Nat.mul_succ,pow_add,mul_right_comm,hl];push_cast;linear_combination h2

lemma P_dom {μ ζ:ℂ}(hμ:‖μ‖<1)(hζ:0<ζ.re):greenPotential Deg.d (X.Y.ψ μ) 0<ζ.re:=by
  obtain ⟨Φ,a,β,_,hw⟩:=W.wake
  rw [greenPotential_zero_of_mem Deg.hd (hw.sub ⟨μ,mem_ball_zero_iff.2 hμ,rfl⟩)]
  exact hζ

lemma P_diff {μ ζ:ℂ}(hμ:‖μ‖<1)(hNear:‖μ-1‖<Real.exp Λ)(hζ:0<ζ.re):DifferentiableAt ℂ (fun a=>W.P a ζ) μ:=by
  have ha:AnalyticAt ℂ X.Y.ψ μ:=X.Y.ψ_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hNear))
  exact (logRay_analyticAt_moving Deg.hd ha (W.P_dom hμ hζ)).differentiableAt

omit W in
lemma small {J:ℝ}(hJ:1/rad Λ<J):0<J∧‖((-1/J:ℝ):ℂ)‖<rad Λ∧((-1/J:ℝ):ℂ).re<0∧
    exp ((-1/J:ℝ):ℂ)=(Real.exp (-1/J):ℂ):=by
  have hr:=Visits.rad_pos (Λ:=Λ)
  have h0:0<J:=lt_trans (by positivity) hJ
  refine ⟨h0,?_,?_,(ofReal_exp _).symm⟩
  · rw [norm_real,Real.norm_eq_abs,neg_div,abs_neg,abs_of_pos (by positivity),div_lt_iff₀ h0]
    rwa [div_lt_iff₀ hr,mul_comm] at hJ
  · rw [ofReal_re,neg_div];have:=one_div_pos.2 h0;linarith

lemma y_eq {J:ℝ}(hJ:1/rad Λ<J)(d:ℕ)(s:ℝ):W.y d s (Real.exp (-1/J))=X.B ((-1/J:ℝ):ℂ) (W.yz d s):=by
  obtain ⟨_,_,_,he⟩:=small hJ
  simp only [y,P,Full.B,he]

lemma movseq(d:ℕ)(s:ℝ):MovSeq X.Y.toCyc (fun m μ=>W.P μ ((Deg.d:ℂ)^(X.n*m)*W.yz d s)):=by
  have hre(N:ℕ):0<(((Deg.d:ℂ)^N)*W.yz d s).re:=by
    rw [show ((Deg.d:ℂ)^N)=(((Deg.d:ℝ)^N:ℝ):ℂ) by push_cast;rfl,Complex.re_ofReal_mul]
    exact mul_pos (pow_pos (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)) _) (W.yz_re d s)
  refine ⟨fun m=>⟨fun μ hμ hNear=>W.P_diff hμ hNear (hre _),fun t ht ht' hb=>?_⟩,fun m t ht ht'=>?_⟩
  · have he:=X.Y.c_eq t ht
    have hdom:=W.P_dom ht' (hre (X.n*m))
    have hG:HasGreen (X.Y.c t) (W.P (1+exp t) ((Deg.d:ℂ)^(X.n*m)*W.yz d s)) (((Deg.d:ℂ)^(X.n*m)*W.yz d s).re):=by
      rw [he]
      change _=greenPotential Deg.d (X.Y.ψ (1+exp t)) _
      exact (logRay_potential Deg.hd hdom).symm
    exact (hre (X.n*m)).ne' (hG.eq_zero hb)
  · rw [Cyc.F,X.Y.c_eq t ht]
    unfold P
    rw [logRay_iterate Deg.hd (W.P_dom ht' (hre (X.n*m))) X.Y.n]
    congr 1
    rw [Nat.mul_succ,pow_add]
    push_cast
    ring

lemma y_shift {J:ℝ}(hJ:1/rad Λ<J){d m:ℕ}(hm:m≤d)(hd:d≤W.q)(s:ℝ):
    W.P (Real.exp (-1/J)) ((Deg.d:ℂ)^(X.n*m)*W.yz d s)=W.y (d-m) s (Real.exp (-1/J)):=by
  obtain ⟨_,h1,h2,h3⟩:=small hJ
  have e:(Deg.d:ℂ)^(X.n*m)*W.yz d s=dp ((Deg.d:ℝ)^(X.n*m)*W.ga d) (X.n*(d+s)-1-(X.n*m:ℕ)):=dp_mul _ _ _
  rw [y_eq W hJ,e,←h3]
  change X.B ((-1/J:ℝ):ℂ) _=X.B ((-1/J:ℝ):ℂ) _
  exact (X.bot _ h1).congr (by push_cast [Nat.cast_sub hm];ring) (by rw [W.G_zero h1 h2];exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)) _) (W.ga_shift hm hd)

lemma y_cont {J:ℝ}(hJ:1/rad Λ<J)(d:ℕ):Continuous fun s:ℝ=>W.y d s (Real.exp (-1/J)):=by
  obtain ⟨_,h1,h2,_⟩:=small hJ
  simp only [W.y_eq hJ]
  refine (X.bot _ h1).diff.continuousOn.comp_continuous ?_ fun s=>?_ 
  · exact (dp_cont _).comp (by fun_prop)
  · rw [mem_ofPred_eq,W.G_zero h1 h2];exact W.yz_re d s

lemma y_green {J:ℝ}(hJ:1/rad Λ<J)(hs:(sJ J).re<Λ)(d:ℕ)(s:ℝ):
    HasGreen (X.Y.c (sJ J)) (W.y d s (Real.exp (-1/J))) ((Deg.d:ℝ)^(-(X.n*(d+s)-1))):=by
  obtain ⟨h0,h1,h2,h3⟩:=small hJ
  have he:=Cyc.one_add_exp_sJ h0
  rw [X.Y.c_eq _ hs,he.1,W.y_eq hJ,←h3]
  change _=X.G ((-1/J:ℝ):ℂ) (X.B ((-1/J:ℝ):ℂ) (W.yz d s))
  rw [(X.bot _ h1).green _ (by rw [W.G_zero h1 h2];exact W.yz_re d s),yz,dp_re]

end Sb

/-- Uniform genuine center seed supplied by the physical all-pair
Lemma 11.1 and actual based inverse turns (§19.1 at the center). -/
def CenterSeed {𝓒:Set (Cyc.Sat C Λ)} (D:∀X∈𝓒,Disks X):Prop:=
  ∀ a:ℝ,1≤a→∃ K:ℝ,∃ N:ℕ,1≤K∧∀(X:Full C Λ)(hX:X.sat∈𝓒)(W:Sb X (D _ hX)),N≤X.k→
    ∀d:ℕ,K*X.U≤d→d≤W.q→∀s:ℝ,-4≤s→W.diskP 0 (W.yz d s)∈(D _ hX).cov 1 '' ball 0 (1-a/X.k)

theorem lemma_19_1 (hC:0<C)(hS:Schottky){𝓒:Set (Cyc.Sat C Λ)} {D:∀X∈𝓒,Disks X}
    (hSeed:CenterSeed D)(hI:InjDisks 𝓒 D){lam:ℝ}(hl:0<lam):
    ∃ J₁:ℝ,1≤J₁∧∀ J₀,J₁≤J₀→∃ (K:ℝ)(N:ℕ),∀(X:Full C Λ)(hX:X.sat∈𝓒)(W:Sb X (D _ hX)),N≤X.k→
      ∀J∈Icc J₀ (2*J₀),∀d:ℕ,K*X.U≤d→d≤W.q→∀s:ℝ,-4≤s→
        W.y d s (Real.exp (-1/J))∈X.Y.inside 1 (sJ J) lam:=by
  obtain ⟨J₁,h1,H1⟩:=Cyc.lemma_17_6 hC hS hI hl
  obtain ⟨N'',J'',hJ'',hCut⟩:=Cyc.real_cutoff (C:=C) (Λ:=Λ) (Cyc.lim_s (C:=C) Λ)
  refine ⟨max J₁ J'',h1.trans (le_max_left _ _),fun J₀ hJ₀=>?_⟩
  obtain ⟨a,ha,N,H⟩:=H1 J₀ ((le_max_left _ _).trans hJ₀)
  obtain ⟨K,N',_,H'⟩:=hSeed a ha
  refine ⟨K,max N (max N' N''),fun X hX W hk J hJ d hd hdq s hs=>?_⟩
  have hJpos:0<J:=by linarith [hJ.1,hJ₀,h1,le_max_left J₁ J'']
  have hsJ:(sJ J).re<Λ:=hCut X.Y.toCyc ((le_max_right _ _).trans ((le_max_right _ _).trans hk)) J ((le_max_right _ _).trans (hJ₀.trans hJ.1)) 1
  let W₀:=W
  have hIn:=H X.sat hX ((le_max_left _ _).trans hk) J hJ 1 (fun w=>W₀.diskP w (W₀.yz d s))
    (W₀.disk_diff _ (W₀.yz_re d s)) (fun i w hw=>(W₀.disk_esc _ (W₀.yz_re d s) i w hw).1)
    (fun i w hw=>(W₀.disk_esc _ (W₀.yz_re d s) i w hw).2)
    (H' X hX W ((le_max_left _ _).trans ((le_max_right _ _).trans hk)) d hd hdq s hs)
  rw [W₀.disk_radial J hJpos hsJ _ (W₀.yz_re d s)] at hIn
  exact hIn

end GeneralMultibrot.ActualSibling19
