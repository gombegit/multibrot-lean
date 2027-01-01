/- Actual moving based disks: inverse lifts at the new parameter
are constructed by true all-root holomorphic continuation. Only the
metric QI of an arbitrary lifted motion remains an analytic input. -/
module
public import GeneralMultibrot.UnboundedMovingActualConf
public import GeneralMultibrot.UnboundedMovingInverseMotion
public import GeneralMultibrot.LittleCycleDynamics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.UnboundedMotionRelativeQI
open GeneralMultibrot.UnboundedMotionDisplaceAux GeneralMultibrot.Slod
open GeneralMultibrot.UnboundedMovingActualConf GeneralMultibrot.UnboundedMovingInverseMotion
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.UnboundedMovingActualStep
set_option maxHeartbeats 2800000

/-- Explicit analytic input: ordinary coarse QI of actual lifts
of genuine holomorphic time maps through finite-puncture disks. -/
def ActualMotionQI (C:ℝ):Prop :=
  ∀(M:Motion)(W:Finset ℂ)(s α α':ℂ)(P Q h:ℂ→ℂ),‖s‖≤1/2 →
    Based (W:Set ℂ)ᶜ α P → Based (M.H s '' (W:Set ℂ))ᶜ α' Q →
    Lift P Q (M.H s) h → QI C h

noncomputable def relativeBound {C:ℝ}(hC:1≤C):ℝ:=Classical.choose (actual_relative_motion_lifts hC)
lemma relativeBound_nonneg {C:ℝ}(hC:1≤C):0≤relativeBound hC:=(Classical.choose_spec (actual_relative_motion_lifts hC)).1

/-- The separate modulus estimate for genuine lifted motions. -/
def ActualMotionModulus:Prop :=
  ∀(M:Motion)(W:Finset ℂ)(s α α':ℂ)(P Q h:ℂ→ℂ),‖s‖≤1/2 →
    Based (W:Set ℂ)ᶜ α P → Based (M.H s '' (W:Set ℂ))ᶜ α' Q →
    Lift P Q (M.H s) h →
    ∀ρ t:ℝ,0<ρ → ρ<1 → 0<t → t<1 →
      ((∀u:ℂ,‖u‖=ρ → t≤‖h u‖) → Real.log (1/ρ)≤3*Real.log (1/t)) ∧
      ((∀u:ℂ,‖u‖=ρ → ‖h u‖≤t) → Real.log (1/t)≤3*Real.log (1/ρ))

/-- Genuine finite moving cycle, vertex motion and puncture avoidance
at every parameter of a step. The initial and terminal based disks
are actual holomorphic universal covers. -/
structure Step {ι:Type*}(d k nm:ℕ)(c:ℂ→ℂ)(w:ι→ℂ→ℂ)(a:ℤ→ℂ→ℂ)
    (W:Finset ℂ)(s:ℂ)(P Q:ℤ→ℂ→ℂ)(ε:ℝ)(M:Motion):Prop where
  hd:2≤d
  hs:‖s‖≤1/2
  cD:DifferentiableOn ℂ c (ball 0 1)
  wD:∀i,DifferentiableOn ℂ (w i) (ball 0 1)
  aD:∀i,DifferentiableOn ℂ (a i) (ball 0 1)
  wI:∀i j,∀t∈ball (0:ℂ) 1,w i t=w j t→EqOn (w i) (w j) (ball 0 1)
  wP:∀t∈ball (0:ℂ) 1,MapsTo (criticalIter d (c t)) (range fun i=>w i t) (range fun i=>w i t)
  aP:∀t∈ball (0:ℂ) 1,∀i,criticalIter d (c t) (a i t)=a (i+1) t
  W0:(W:Set ℂ)=range fun i=>w i 0
  wM:∀i,∀t∈ball (0:ℂ) 1,M.H t (w i 0)=w i t
  aM:∀i,∀t∈ball (0:ℂ) 1,M.H t (a i 0)=a i t
  cf:Conf d k nm (c 0) (W:Set ℂ) (fun i=>a i 0) P ε
  based':∀i,Based (M.H s '' (W:Set ℂ))ᶜ (a i s) (Q i)
  per':∀i,Q (i+nm)=Q i
  avoid:∀t∈ball (0:ℂ) 1,∀i,∀u∈ball (0:ℂ) (1-ε),
    ∀ (l:ℕ),1≤l → l≤k*nm → M.H t (P i u)≠criticalOrbit d (c t) l

namespace Step
variable {ι:Type*}{d k nm:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}{a:ℤ→ℂ→ℂ}
    {W:Finset ℂ}{s:ℂ}{P Q:ℤ→ℂ→ℂ}{ε:ℝ}{M:Motion}
    (D:Step d k nm c w a W s P Q ε M)
include D
lemma s_mem:s∈ball (0:ℂ) 1:=mem_D.2 (by linarith [D.hs])
lemma a_iter (t:ℂ)(ht:t∈ball (0:ℂ) 1)(i:ℤ)(m:ℕ):
    (criticalIter d (c t))^[m] (a i t)=a (i+m) t:=by
  induction m with
  |zero=>simp
  |succ m ih=>rw [iterate_succ_apply',ih,D.aP t ht];push_cast;rw [add_assoc]
lemma image_w (t:ℂ)(ht:t∈ball (0:ℂ) 1):M.H t '' (W:Set ℂ)=range fun i=>w i t:=by
  rw [D.W0]
  ext z
  constructor
  · rintro ⟨x,⟨i,rfl⟩,rfl⟩;exact ⟨i,(D.wM i t ht).symm⟩
  · rintro ⟨i,rfl⟩;exact ⟨w i 0,⟨i,rfl⟩,D.wM i t ht⟩
lemma terminalOpen:IsOpen (M.H s '' (W:Set ℂ))ᶜ:=
  (W.finite_toSet.image _).isClosed.isOpen_compl
lemma complement_iff (z:ℂ):M.H s z∈(M.H s '' (W:Set ℂ))ᶜ↔z∈(W:Set ℂ)ᶜ:=by
  rw [mem_compl_iff,mem_compl_iff,(M.H s).injective.mem_set_image]

/-- Literal (7.2) for the new true moving inverse lift, including
holomorphy on the moved physical image, preservation of the marked
root and the endpoint metric transfer. -/
theorem transfer {C:ℝ}(hC:1≤C)(hQ:ActualMotionQI C):
    ∀(h g:ℤ→ℂ→ℂ),
      (∀i,Lift (P i) (Q i) (M.H s) (h i)) →
      (∀i,ContinuousOn (g i) (ball 0 1)) →
      (∀i,∀u∈ball (0:ℂ) 1,g i u∈ball (0:ℂ) 1) →
      (∀i,∀u∈ball (0:ℂ) 1,g i (h i u)=u) →
      (∀i,∀u∈ball (0:ℂ) 1,h i (g i u)=u) →
      (∀i,g i 0=0) →
      ∀(i:ℤ){j:ℕ},j≤k*nm → ∀{I:ℂ→ℂ},
      InvLift d (c 0) (P i) (P (i-j)) j (1-ε) I →
      ∃I':ℂ→ℂ,DifferentiableOn ℂ I' {v∈ball (0:ℂ) 1|g i v∈ball (0:ℂ) (1-ε)} ∧
        MapsTo I' {v∈ball (0:ℂ) 1|g i v∈ball (0:ℂ) (1-ε)} (ball 0 1)∧I' 0=0∧
        (∀v∈{v∈ball (0:ℂ) 1|g i v∈ball (0:ℂ) (1-ε)},(criticalIter d (c s))^[j] (Q (i-j) (I' v))=Q i v)∧
        (∀x∈ball (0:ℂ) (1-ε),dD (I' (h i x)) (h (i-j) (I x))≤relativeBound hC)∧
        (∀x∈ball (0:ℂ) (1-ε),∀y∈ball (0:ℂ) (1-ε),dD (I' (h i x)) (I' (h i y))≤C*(1+dD (I x) (I y))):=by
  let C₁:=relativeBound hC
  have hClose:=(Classical.choose_spec (actual_relative_motion_lifts hC)).2
  intro h g hh hgc hgm hgh hhg hg0 i j hj I hI
  let O:Set ℂ:=⋃i:ℤ,P i '' ball 0 (1-ε)
  have hSub:=D.cf.sub_D
  have hε:0<1-ε:=by linarith [D.cf.ε_le]
  have hOW:Disjoint O (range fun i=>w i 0):=by
    rw [←D.W0,disjoint_left]
    intro x hx hwx
    obtain ⟨i,u,hu,rfl⟩:=mem_iUnion.1 hx
    exact (D.cf.based i).maps u (hSub hu) hwx
  have hOa:∀i,a i 0∈O:=fun i=>mem_iUnion.2 ⟨i,0,mem_ball_self hε,(D.cf.based i).zero⟩
  have hOcrit:∀t∈ball (0:ℂ) 1,∀x∈O,M.H t x∉criticalValueSet d (c t) j:=by
    intro t ht x hx
    obtain ⟨i,u,hu,rfl⟩:=mem_iUnion.1 hx
    exact not_mem_criticalValueSet_iff.2 fun l hl hlj=>D.avoid t ht i u hu l hl (hlj.trans hj)
  obtain ⟨G,hGw,hGa,hGe⟩:=actual_inverse_marked_motion (by have :=D.hd;omega:0<d) j D.cD w a D.wD D.aD D.wI D.wP
    (fun t ht i=>D.a_iter t ht i j) M D.wM D.aM O hOW hOa hOcrit
  have hW:∀ t∈ball (0:ℂ) 1,∀x∈W,M.H t x=G.H t x:=by
    intro t ht x hx
    have hx':x∈range fun i=>w i 0:=D.W0 ▸ hx
    obtain ⟨i,rfl⟩:=hx'
    rw [D.wM i t ht,hGw i t ht]
  have hY:MapsTo (G.H s) ((W:Set ℂ)ᶜ) ((M.H s '' (W:Set ℂ))ᶜ):=by
    intro z hz hGz
    obtain ⟨x,hx,he⟩:=hGz
    rw [hW s D.s_mem x hx] at he
    exact hz (by rw [←(G.H s).injective he];exact hx)
  obtain ⟨γ,hγ⟩:=actual_based_motion_lift (D.cf.based (i-j)) (D.based' (i-j)) D.terminalOpen hY (hGa (i-j) s D.s_mem)
  have hSetEq:G.H s '' (W:Set ℂ)=M.H s '' (W:Set ℂ):=
    image_congr (fun x hx=>(hW s D.s_mem x hx).symm)
  have hQγ:QI C γ:=hQ G W s _ _ (P (i-j)) (Q (i-j)) γ D.hs (D.cf.based _) (hSetEq.symm ▸ D.based' _) hγ
  have hQh:QI C (h (i-j)):=hQ M W s _ _ (P (i-j)) (Q (i-j)) _ D.hs (D.cf.based _) (D.based' _) (hh _)
  have hCloseγ:∀u∈ball (0:ℂ) 1,dD (γ u) (h (i-j) u)≤C₁:=by
    intro u hu
    rw [dD_eq_dd,GeneralMultibrot.UnboundedDiskMetric.dd_comm]
    exact hClose M G W s _ _ (P (i-j)) (Q (i-j)) (h (i-j)) γ D.hs hW
      (fun t ht=>by rw [D.aM _ t ht,hGa _ t ht]) (D.aM _ s D.s_mem)
      (D.cf.based _) (D.based' _) (hh _) hγ hQh hQγ u hu
  let U:Set ℂ:={v∈ball (0:ℂ) 1|g i v∈ball (0:ℂ) (1-ε)}
  have hUo:IsOpen U:=(hgc i).isOpen_inter_preimage isOpen_ball isOpen_ball
  let I':ℂ→ℂ:=fun v=>γ (I (g i v))
  have hm:MapsTo I' U (ball 0 1):=fun v hv=>hγ.maps _ (hI.maps hv.2)
  have heq:∀v∈U,(criticalIter d (c s))^[j] (Q (i-j) (I' v))=Q i v:=by
    intro v hv
    have e1:=hI.eq _ hv.2
    change (criticalIter d (c s))^[j] (Q (i-j) (γ (I (g i v))))=Q i v
    rw [hγ.eq _ (hI.maps hv.2),hGe s D.s_mem _ (by rw [e1];exact mem_iUnion.2 ⟨i,_,hv.2,rfl⟩),
      e1,←(hh i).eq _ (hSub hv.2),hhg i v hv.1]
  refine ⟨I',?_,hm,by simp [I',hg0,hI.zero,hγ.zero],heq,?_,?_⟩
  · have hI'c:ContinuousOn I' U:=
      hγ.cont.comp (hI.diff.continuousOn.comp ((hgc i).mono fun v hv=>hv.1) (fun v hv=>hv.2))
        (fun v hv=>hI.maps hv.2)
    let q:ℂ→ℂ:=fun u=>(criticalIter d (c s))^[j] (Q (i-j) u)
    have hqD:DifferentiableOn ℂ q (ball 0 1):=
      (differentiable_iterate d (c s) j).comp_differentiableOn (D.based' (i-j)).diff
    refine differentiableOn_of_lift hUo ((D.based' i).diff.mono fun v hv=>hv.1) hI'c heq (p:=q) ?_
    intro v hv
    have htarg:(criticalIter d (c s))^[j] (Q (i-j) (I' v))∉criticalValueSet d (c s) j:=by
      rw [heq v hv,←hhg i v hv.1,(hh i).eq _ (hSub hv.2)]
      exact not_mem_criticalValueSet_iff.2 fun l hl hlj=>D.avoid s D.s_mem i _ hv.2 l hl (hlj.trans hj)
    have hDer:=GeneralMultibrot.LittleCycleDynamics.iterate_deriv_ne_zero D.hd (c s) j htarg
    have hQDer:= (D.based' (i-j)).univ.deriv_ne _ (hm hv)
    have h1:=((differentiable_iterate d (c s) j) (Q (i-j) (I' v))).hasDerivAt.comp (I' v)
      (((D.based' (i-j)).diff.differentiableAt (isOpen_ball.mem_nhds (hm hv))).hasDerivAt)
    have hEq':deriv q (I' v)=_:=h1.deriv
    exact ⟨_,by rw [hEq'];exact mul_ne_zero hDer hQDer,(hqD.analyticAt (isOpen_ball.mem_nhds (hm hv))).hasStrictDerivAt⟩
  · intro x hx
    change dD (γ (I (g i (h i x)))) (h (i-j) (I x))≤C₁
    rw [hgh i x (hSub hx)]
    exact hCloseγ _ (hI.maps hx)
  · intro x hx y hy
    change dD (γ (I (g i (h i x)))) (γ (I (g i (h i y))))≤_
    rw [hgh i x (hSub hx),hgh i y (hSub hy)]
    simp only [dD_eq_dd]
    exact (hQγ _ (hI.maps hx) _ (hI.maps hy)).1

end Step
end GeneralMultibrot.UnboundedMovingActualStep
