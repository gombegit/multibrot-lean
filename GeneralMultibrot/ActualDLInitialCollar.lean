/-
Private general-degree Multibrot. The actual low-collar branch of
a wave leaf family is obtained from its genuinely embedded source
collar. The chosen maximal initial lift agrees with that exact
branch throughout its marked low tail.
-/
module
public import GeneralMultibrot.ActualDLMaximalInitialLift
public import GeneralMultibrot.ActualFullLiftTrimMetric

@[expose] public section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
noncomputable section
namespace GeneralMultibrot.ActualDLMaximalInitialLift
set_option maxHeartbeats 1800000

/-- Actual marked initial lift data from the physical inverse
collar of a genuine holomorphic immersion. The chosen seed is
the true analytic inverse on the existing embedded collar O. -/
theorem actual_marked_initial_lift_from_collar {B:ℝ}{q f:ℂ→ℂ}{D O:Set ℂ}
    (hD:IsOpen D)(qd:DifferentiableOn ℂ q (Bx B))(fd:DifferentiableOn ℂ f D)
    (fn:∀z∈D,deriv f z≠0)(hO:IsOpen O)(hOD:O⊆D)(hi:InjOn f O):
    ∃A:MarkedInitialLift B q f D,
      A.L=Bx B∩q⁻¹'(f '' O)∧A.seed=(invFunOn f O)∘q:=by
  let L:=Bx B∩q⁻¹'(f '' O)
  let k:=invFunOn f O
  have hF:IsOpen (f '' O):=TauCeti.isOpen_image_of_differentiableOn_of_injOn hO (fd.mono hOD) hi
  have kd:DifferentiableOn ℂ k (f '' O):=DifferentiableOn.invFunOn (fd.mono hOD) hO hi
  have hL:IsOpen L:=qd.continuousOn.isOpen_inter_preimage (isOpen_Bx B) hF
  have hLeft:∀z∈O,k (f z)=z:=fun z hz=>hi.leftInvOn_invFunOn hz
  have hKmaps:MapsTo k (f '' O) O:=by rintro z ⟨v,hv,rfl⟩;rw [hLeft v hv];exact hv
  have hKright:∀z∈f '' O,f (k z)=z:=by rintro z ⟨v,hv,rfl⟩;rw [hLeft v hv]
  let A:MarkedInitialLift B q f D:=
    ⟨hD,qd,fd,fn,L,hL,inter_subset_left,k∘q,kd.comp (qd.mono inter_subset_left) (fun _ hz=>hz.2),
      fun z hz=>hOD (hKmaps hz.2),fun z hz=>hKright _ hz.2⟩
  exact ⟨A,rfl,rfl⟩

variable {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}(A:MarkedInitialLift B q f D)

/-- The true low marked analytic seed gives the maximal chosen
endpoint at every height in its uniform initial tail, not merely
existence of a possibly different lift. -/
theorem actual_low_seed_endpoint {x s ε t:ℝ}(hx:x∈Ioo 0 B)(hε:0<ε)
    (hs:s∈Ioo (0:ℝ) 1)(hLow:∀x'∈ball x ε,∀y∈Ioc 0 s,linePt x' y∈A.L)
    (ht:t∈Ioc (0:ℝ) s):
    linePt x t∈A.Good∧A.endpoint (linePt x t)=A.seed (linePt x t):=by
  let a:=A.seed∘linePt x
  have hSeg:MapsTo (linePt x) (Icc (t/2) t) A.L:=fun y hy=>
    hLow x (mem_ball_self hε) y ⟨(half_pos ht.1).trans_le hy.1,hy.2.trans ht.2⟩
  have hW:A.LiftWitness x t (t/2) a:=
    ⟨half_pos ht.1,half_lt_self ht.1,⟨ε,hε,fun x' hx' y hy=>hLow x' hx' y
      ⟨hy.1,hy.2.trans ((half_le_self ht.1.le).trans ht.2)⟩⟩,
      A.seeddiff.continuousOn.comp (linePt_continuous x).continuousOn hSeg,
      A.seedmaps.comp hSeg,fun y hy=>A.seed_eq _ (hSeg hy),rfl⟩
  have hBx:linePt x t∈Bx B:=by
    change (linePt x t).re∈Ioo 0 B∧(linePt x t).im∈Ioo (0:ℝ) 1
    simpa only [linePt_re,linePt_im] using And.intro hx (show t∈Ioo (0:ℝ) 1 from
      ⟨ht.1,ht.2.trans_lt hs.2⟩)
  have hG:linePt x t∈A.Good:=⟨hBx,t/2,a,by simpa only [linePt_re,linePt_im] using hW⟩
  exact ⟨hG,A.endpoint_eq hG hW⟩

end GeneralMultibrot.ActualDLMaximalInitialLift
