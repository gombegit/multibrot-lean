/- Actual ordinary marked-step existence from true polynomial orbit
labels. The positive critical prefix is included in the same
holomorphic motion (unlike the initial center step, where it splits). -/
module
public import GeneralMultibrot.UnboundedMovingActualStep
public import GeneralMultibrot.ActualMarkedMotionFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingActualStep GeneralMultibrot.UnboundedMovingActualConf
open GeneralMultibrot.ActualMarkedMotionFamily GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.Slod
namespace GeneralMultibrot.UnboundedMovingStepData
set_option maxHeartbeats 1500000

structure Track {ι:Type*}(d k nm:ℕ)(c:ℂ→ℂ)(w:ι→ℂ→ℂ)(a:ℤ→ℂ→ℂ):Prop where
  hd:2≤d
  hk:2≤k
  hn:0<nm
  cD:DifferentiableOn ℂ c (ball 0 1)
  wD:∀i,DifferentiableOn ℂ (w i) (ball 0 1)
  aD:∀i,DifferentiableOn ℂ (a i) (ball 0 1)
  wI:∀i j,∀t∈ball (0:ℂ) 1,w i t=w j t→w i=w j
  aI:∀i j,∀t∈ball (0:ℂ) 1,a i t=a j t→a i=a j
  wP:∀t∈ball (0:ℂ) 1,MapsTo (criticalIter d (c t)) (range fun i=>w i t) (range fun i=>w i t)
  aP:∀t∈ball (0:ℂ) 1,∀i,criticalIter d (c t) (a i t)=a (i+1) t
  wa:∀i j,∀t∈ball (0:ℂ) 1,w i t≠a j t

structure FreePrefix {ι:Type*}(d k nm:ℕ)(c:ℂ→ℂ)(w:ι→ℂ→ℂ)(a:ℤ→ℂ→ℂ):Prop where
  zI:∀t∈ball (0:ℂ) 1,InjOn (fun l:ℕ=>criticalOrbit d (c t) l) (Icc 1 (k*nm))
  zw:∀t∈ball (0:ℂ) 1,∀l∈Icc 1 (k*nm),∀i,criticalOrbit d (c t) l≠w i t
  za:∀t∈ball (0:ℂ) 1,∀l∈Icc 1 (k*nm),∀i,criticalOrbit d (c t) l≠a i t

theorem actual_marked_track_motion {ι:Type*}{d k nm:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}
    {a:ℤ→ℂ→ℂ}(T:Track d k nm c w a):
    ∃M:Motion,(∀i,∀t∈ball (0:ℂ) 1,M.H t (w i 0)=w i t)∧
             (∀i,∀t∈ball (0:ℂ) 1,M.H t (a i 0)=a i t):=by
  let U:Set (ℂ→ℂ):=range w∪range a
  have hD:∀g∈U,DifferentiableOn ℂ g (ball 0 1):=by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    exacts [T.wD _,T.aD _]
  have hI:∀g∈U,∀h∈U,∀t∈ball (0:ℂ) 1,g t = h t → g = h:=by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) _ (⟨j,rfl⟩|⟨j,rfl⟩) t ht he
    exacts [T.wI i j t ht he,(T.wa i j t ht he).elim,(T.wa j i t ht he.symm).elim,T.aI i j t ht he]
  obtain ⟨M,hM⟩:=motion_of_marked_functions hD hI
  exact ⟨M,fun i=>hM _ (Or.inl (mem_range_self i)),fun i=>hM _ (Or.inr (mem_range_self i))⟩

theorem actual_free_track_motion {ι:Type*}{d k nm:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}
    {a:ℤ→ℂ→ℂ}(T:Track d k nm c w a)(Z:FreePrefix d k nm c w a):
    ∃M:Motion,(∀i,∀t∈ball (0:ℂ) 1,M.H t (w i 0)=w i t)∧
             (∀i,∀t∈ball (0:ℂ) 1,M.H t (a i 0)=a i t)∧
             (∀l∈Icc 1 (k*nm),∀t∈ball (0:ℂ) 1,
               M.H t (criticalOrbit d (c 0) l)=criticalOrbit d (c t) l):=by
  let z:ℕ→ℂ→ℂ:=fun l t=>criticalOrbit d (c t) l
  let U:Set (ℂ→ℂ):=range w∪range a∪(z '' Icc 1 (k*nm))
  have hD:∀g∈U,DifferentiableOn ℂ g (ball 0 1):=by
    rintro _ ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨l,hl,rfl⟩)
    exacts [T.wD _,T.aD _,(differentiable_criticalOrbit d l).comp_differentiableOn T.cD]
  have hI:∀g∈U,∀h∈U,∀t∈ball (0:ℂ) 1,g t = h t → g = h:=by
    rintro _ ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,hi,rfl⟩) _ ((⟨j,rfl⟩|⟨j,rfl⟩)|⟨j,hj,rfl⟩) t ht he
    exacts [T.wI i j t ht he,(T.wa i j t ht he).elim,(Z.zw t ht j hj i he.symm).elim,
      (T.wa j i t ht he.symm).elim,T.aI i j t ht he,(Z.za t ht j hj i he.symm).elim,
      (Z.zw t ht i hi j he).elim,(Z.za t ht i hi j he).elim,congrArg z (Z.zI t ht hi hj he)]
  obtain ⟨M,hM⟩:=motion_of_marked_functions hD hI
  exact ⟨M,fun i=>hM _ (Or.inl (Or.inl (mem_range_self i))),
    fun i=>hM _ (Or.inl (Or.inr (mem_range_self i))),
    fun l hl=>hM _ (Or.inr ⟨l,hl,rfl⟩)⟩

theorem actual_free_step {ι:Type*}{d k nm:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}
    {a:ℤ→ℂ→ℂ}(T:Track d k nm c w a)(Z:FreePrefix d k nm c w a)
    {W:Finset ℂ}(hW:(W:Set ℂ)=range fun i=>w i 0)
    {s:ℂ}(hs:‖s‖≤1/2){P Q:ℤ→ℂ→ℂ}{ε:ℝ}
    (hCf:Conf d k nm (c 0) (W:Set ℂ) (fun i=>a i 0) P ε)
    (hB:∀i,Based (range fun j=>w j s)ᶜ (a i s) (Q i))(hPer:∀i,Q (i+nm)=Q i):
    ∃M:Motion,Step d k nm c w a W s P Q ε M:=by
  obtain ⟨M,hw,ha,hZ⟩:=actual_free_track_motion T Z
  have hsD:s∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (by linarith)
  have hIm:M.H s '' (W:Set ℂ)=range fun i=>w i s:=by
    rw [hW]
    ext z
    constructor
    · rintro ⟨x,⟨i,rfl⟩,rfl⟩
      exact ⟨i,(hw i s hsD).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨w i 0,⟨i,rfl⟩,hw i s hsD⟩
  refine ⟨M,⟨T.hd,hs,T.cD,T.wD,T.aD,fun i j t ht h=>by rw [T.wI i j t ht h];exact fun _ _ => rfl,
    T.wP,T.aP,hW,hw,ha,hCf,fun i=>hIm.symm ▸ hB i,hPer,?_⟩⟩
  intro t ht i u hu l hl hln he
  rw [←hZ l ⟨hl,hln⟩ t ht] at he
  exact hCf.avoid i u hu l hl hln ((M.H t).injective he)

end GeneralMultibrot.UnboundedMovingStepData
