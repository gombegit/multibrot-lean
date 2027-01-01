/- Recovery reconstruction: actual joint regular source
coordinates of the original maximal marked partial leaves, and
the simultaneous true factor-cover lift field. No independent
upper leaf choices or relabeling along its length. -/
module
public import GeneralMultibrot.ActualALEscapingPartialFlow
public import GeneralMultibrot.PrimitiveIndexedLiftField
public import GeneralMultibrot.ActualALUpperPartialFlow
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.PrimitiveCountablePhysicalCoverCharts
open GeneralMultibrot.PrimitiveVerticalInitialSamples GeneralMultibrot.PrimitiveMeasurableLiftPatching
open GeneralMultibrot.PrimitiveIndexedLiftField
namespace GeneralMultibrot.ActualALIndexedPartialLift
set_option maxHeartbeats 2600000
variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{f:ℂ→ℂ}{D E:Set ℂ}
variable (L:∀i,MarkedInitialLift (X i) (q i) f D)
def point(z:ℝ×ℝ):ℂ:=linePt z.1 z.2
theorem point_cont:Continuous point:=by unfold point linePt;fun_prop
def Ω (j:Fin m):Set (ℝ×ℝ):=point⁻¹'(L j).Good∩((L j).endpoint∘point)⁻¹'E
theorem actual_omega_open (hE:IsOpen E)(j:Fin m):IsOpen (Ω (E:=E) L j):=by
  have hO:=(L j).actual_partial_lift_open_holomorphic
  exact (hO.2.2.1.continuousOn.comp point_cont.continuousOn (fun _ hz=>hz)).isOpen_inter_preimage
    (hO.1.preimage point_cont) hE
def srcMap(j:Fin m):C(Ω (E:=E) L j,E):=
  ⟨fun z=>⟨(L j).endpoint (point z.val),z.property.2⟩,
    (((L j).actual_partial_lift_open_holomorphic.2.2.1.continuousOn.comp_continuous
      (point_cont.comp continuous_subtype_val) (fun z=>z.property.1))).subtype_mk _⟩

theorem initial_domain_sub (j:Fin m):initialDomain (Ω (E:=E) L j)⊆Ω (E:=E) L j:=by
  intro z hz
  obtain ⟨k,hk,hV⟩:=mem_iUnion.1 hz
  have he:=hV 1
  simpa[GeneralMultibrot.PrimitiveVerticalCoverLiftContinuity.affine] using he

theorem actual_base_value_coordinate (j:Fin m)(z:initialDomain (Ω (E:=E) L j)):
    ((baseValue (Ω (E:=E) L j) (srcMap (E:=E) L j) z : E):ℂ)=(L j).endpoint (point z.val):=rfl

theorem actual_true_prefix (j:Fin m){x t:ℝ}(ht:0<t)
    (hL:∀s∈Ioc (0:ℝ) t,linePt x s∈(L j).Good)
    (hE:∀s∈Ioc (0:ℝ) t,(L j).endpoint (linePt x s)∈E):
    (x,t)∈initialDomain (Ω (E:=E) L j):=
  actual_prefix_in_initial_domain _ ht (fun s hs=>⟨hL s hs,hE s hs⟩)

theorem actual_indexed_base_injection
    (hI:∀j,InjOn (q j) (Bx (X j)))
    (hD:∀i j,i≠j→Disjoint (q i '' Bx (X i)) (q j '' Bx (X j))):
    ∀(i j:Fin m)(z:initialDomain (Ω (E:=E) L i))(v:initialDomain (Ω (E:=E) L j)),
      baseValue _ (srcMap L i) z=baseValue _ (srcMap L j) v→i=j∧z.val=v.val:=by
  intro i j z v he
  have hzi:point z.val∈(L i).Good:=(initial_domain_sub L i z.property).1
  have hvj:point v.val∈(L j).Good:=(initial_domain_sub L j v.property).1
  have hEq:(L i).endpoint (point z.val)=(L j).endpoint (point v.val):=congrArg Subtype.val he
  have hTarget:q i (point z.val)=q j (point v.val):=by
    rw[←((L i).endpoint_maps_eq hzi).2,←((L j).endpoint_maps_eq hvj).2,hEq]
  have hzB:point z.val∈Bx (X i):=(L i).actual_partial_lift_open_holomorphic.2.1 hzi
  have hvB:point v.val∈Bx (X j):=(L j).actual_partial_lift_open_holomorphic.2.1 hvj
  have hij:i=j:=by
    by_contra hn
    exact disjoint_left.1 (hD i j hn) (mem_image_of_mem _ hzB) ⟨point v.val,hvB,hTarget.symm⟩
  subst j
  have hzv:point z.val=point v.val:=hI i hzB hvB hTarget
  exact ⟨rfl,Prod.ext (by simpa[point,linePt] using congrArg Complex.re hzv)
    (by simpa[point,linePt] using congrArg Complex.im hzv)⟩

end GeneralMultibrot.ActualALIndexedPartialLift
