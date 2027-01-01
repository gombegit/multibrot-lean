/- Boundary status is invariant under the actual finite rotation used
to normalize the characteristic external access. No hyperbolicity
density assumption. -/
module
public import GeneralMultibrot.RigidityGlobalTransfer
public import GeneralMultibrot.ActualPrimitiveGivenChartMarkNormalize
public import GeneralMultibrot.ActualPrimitiveDHNormalizedCoefficientGraph
public import GeneralMultibrot.ActualPrimitiveSewnPhysicalChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualPrimitiveGivenChartMarkNormalize GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualPrimitiveDHNormalizedCoefficientGraph GeneralMultibrot.ActualPrimitiveSewnPhysicalChart
namespace GeneralMultibrot.ActualPrimitiveMarkedModelBoundary
set_option maxHeartbeats 2500000

theorem actual_rotation_multibrot_frontier {d:ℕ}{v:ℂ}(hv:v≠0)(hPow:v^d=v)(a:ℂ):
    v*a∈frontier (multibrotSet d)↔a∈frontier (multibrotSet d):=by
  let H:=Homeomorph.mulLeft₀ v hv
  have h0:H 0=0:=by change v*0=0;simp
  have ha(x:ℂ):x∈multibrotSet d↔H x∈multibrotSet d:=by
    apply mem_multibrot_iff_of_conjugacy h0
    intro z
    change v*(z^d+x)=(v*z)^d+v*x
    rw[mul_add,mul_pow,hPow]
  have hImage:H ''multibrotSet d=multibrotSet d:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      exact (ha w).1 hw
    · intro hz
      exact ⟨H.symm z,(ha _).2 (by rwa[H.apply_symm_apply]),H.apply_symm_apply z⟩
  have hFr:H ''frontier (multibrotSet d)=frontier (multibrotSet d):=by rw[H.image_frontier,hImage]
  change H a∈frontier (multibrotSet d)↔a∈frontier (multibrotSet d)
  conv_lhs => rw [←hFr]
  exact H.injective.mem_set_image

theorem actual_marked_reference_boundary_of_graph {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c a b y:ℂ}(hc:c∈multibrotSet d)(R:MarkedReturnData d p c)
    {A B:ℝ}(hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hy:y∈criticalIter d c ''littleFill R.L)(hRep:1<‖cycleMultiplier d c y p‖)
    (hLand:A∈landingAngles d hd c y)
    (hFill:littleFill R.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)})
    {S:ℂ≃ₜℂ}{ψ:ℂ→ℂ}(G:PhysicalChart R a S ψ)
    {r:ℝ}(hr:0<r)
    (hRay:∀t∈Ioo 0 r,rayPt (fun q=>globalChi d hd q.1 q.2) c
      ((phaseAngle A)^(d^(p-1))) t∈R.L.U)
    (hGraph:coefficientGraph (p:=p) hd A B c b)(hb:b∈frontier (multibrotSet d)):
    a∈frontier (multibrotSet d):=by
  obtain ⟨v,W,hv,hP,_,_,_,_,_,_,M,hM⟩:=actual_given_chart_mark_normalization hd hp hc G.parameter R hy hLand hAP
    G.qc G.zero R.L.Uopen (littleFill_subset_U _) Subset.rfl G.conjugate G.fill G.hybrid hr hRay
  have hB:coefficientGraph (p:=p) hd A B c M.a:=⟨y,hRep,hLand,R,hy,hFill,M,rfl⟩
  have he:b=M.a:=coefficientGraph_singleValued hd hp hGraph hB
  have hv0:v≠0:=norm_ne_zero_iff.1 (by rw[hv];norm_num)
  have hInv:v⁻¹≠0:=inv_ne_zero hv0
  have hInvP:(v⁻¹)^d=v⁻¹:=by rw[inv_pow,hP]
  rw[he,hM] at hb
  exact (actual_rotation_multibrot_frontier hInv hInvP a).1 hb

/-- A finite root rotation preserves actual attracting cycles with
exact multipliers, not just the parameter bounded orbit set. -/
theorem actual_rotation_attracting {d:ℕ}(hd:2≤d){v a:ℂ}(hv:v≠0)(hP:v^d=v)
    (ha:HasAttractingCycle d a):HasAttractingCycle d (v*a):=by
  have hRot:v^(d-1)=1:=by
    apply mul_left_cancel₀ hv
    rw[mul_one,←pow_succ',Nat.sub_add_cancel (by omega:d≥1),hP]
  have hOrb(z:ℂ)(n:ℕ):orbitPoint d (v*a) (v*z) n=v*orbitPoint d a z n:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw[orbitPoint_succ,orbitPoint_succ,ih,mul_pow,hP,mul_add]
  have hM(z:ℂ)(n:ℕ):cycleMultiplier d (v*a) (v*z) n=cycleMultiplier d a z n:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw[cycleMultiplier_succ,cycleMultiplier_succ,ih,hOrb,mul_pow,hRot,one_mul]
  obtain ⟨n,z,hPer,hμ⟩:=ha
  exact ⟨n,v*z,⟨hPer.1,by rw[hOrb,hPer.2]⟩,by rwa[hM]⟩

theorem actual_marked_reference_attracting_of_graph {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c a b y:ℂ}(hc:c∈multibrotSet d)(R:MarkedReturnData d p c)
    {A B:ℝ}(hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hy:y∈criticalIter d c ''littleFill R.L)(hRep:1<‖cycleMultiplier d c y p‖)
    (hLand:A∈landingAngles d hd c y)
    (hFill:littleFill R.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)})
    {S:ℂ≃ₜℂ}{ψ:ℂ→ℂ}(G:PhysicalChart R a S ψ)
    {r:ℝ}(hr:0<r)
    (hRay:∀t∈Ioo 0 r,rayPt (fun q=>globalChi d hd q.1 q.2) c
      ((phaseAngle A)^(d^(p-1))) t∈R.L.U)
    (hGraph:coefficientGraph (p:=p) hd A B c b)(hb:HasAttractingCycle d b):
    HasAttractingCycle d a:=by
  obtain ⟨v,W,hv,hP,_,_,_,_,_,_,M,hM⟩:=actual_given_chart_mark_normalization hd hp hc G.parameter R hy hLand hAP
    G.qc G.zero R.L.Uopen (littleFill_subset_U _) Subset.rfl G.conjugate G.fill G.hybrid hr hRay
  have hB:coefficientGraph (p:=p) hd A B c M.a:=⟨y,hRep,hLand,R,hy,hFill,M,rfl⟩
  have he:b=M.a:=coefficientGraph_singleValued hd hp hGraph hB
  have hv0:v≠0:=norm_ne_zero_iff.1 (by rw[hv];norm_num)
  have hInv:v⁻¹≠0:=inv_ne_zero hv0
  have hInvP:(v⁻¹)^d=v⁻¹:=by rw[inv_pow,hP]
  rw[he,hM] at hb
  have hMul:v*(v⁻¹*a)=a:=by rw[←mul_assoc,mul_inv_cancel₀ hv0,one_mul]
  exact hMul ▸ actual_rotation_attracting hd hv0 hP hb


end GeneralMultibrot.ActualPrimitiveMarkedModelBoundary
