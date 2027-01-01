/- Recovery reconstruction: genuine selected canonical target
metric applies to every actual upper occurrence of the same
proper class via the literal radial deformation and original
partial-flow height interval. The metric is on the base plane,
with area ≤ canonical width+1, without a total degree factor. -/
module
public import GeneralMultibrot.ActualALLiteralFlowLength
public import GeneralMultibrot.ActualPrimitiveGaloisTargetChain
public import GeneralMultibrot.ActualALSewnMeasuredUpperFlow
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveUniformPhysicalTargetMetric
open GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualALLiteralFlowLength GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualALSelectedUpperMetric
set_option maxHeartbeats 2800000
variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
variable (C:PhysicalHoles U K)(Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (a:Option (Fin p)→ℝ)(ha:∀i,0≤a i∧a i<L.k i/2)
variable (hCompact:∀C:Set ℂ,IsCompact C→C⊆physicalDomain U K→∀i,Cᶜ∈physicalF U K i)
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
variable (hE:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun i=>radialPush (a i) (L.k i/2)) x)
variable (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun i=>radialPull (a i) (L.k i/2)) x)
variable {Λ S:Type}[MeasurableSpace Λ][MeasurableSpace S]
variable {μ:Measure Λ}{AS:Measure S}(F:Flow μ AS 1)(π:S→ℂ)
variable (b:Arc P h)(M:Rec b)(η:ℝ)
variable (h0:a b.e<η*h b.e)(h1:a b.f<η*h b.f)(hη:η+η<1)
variable (hCost:2*(η+η)*(b.wid+1)≤1)

/-- Actual occurrence of this selected physical target class,
enclosed by its original two literal contact heights. -/
structure Occurrence where
  leaf:Λ
  left:ℝ
  right:ℝ
  lr:left<right
  g:ℝ→ℂ
  diff:DifferentiableOn ℝ g (Ioo left right)
  β:J→trimmed H L a
  marked:AdmissibleTarget H L a (E:=E) b β
  literal:∀t:J,(β t:ℂ)=g (left+(t:ℝ)*(right-left))
  pos:∀t∈Ioo left right,π (F.pos (leaf,t))=g t
  speed:∀t∈Ioo left right,F.speed (leaf,t)=‖deriv g t‖ₑ

include C Ex ha hCompact hE hEi M η h0 h1 hη hCost in
theorem actual_selected_upper_metric:
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (b.wid+1)∧
      ∀O:Occurrence H L a F π (E:=E) b,
        1≤F.len (ρ∘π) O.leaf (Ioo O.left O.right):=by
  obtain ⟨ρ,hρ,hArea,hTest⟩:=actual_uniform_target_class_metric H L C Ex a ha
    C.openDomain hCompact hE hEi b M η h0 h1 hη hCost
  refine ⟨ρ,hρ,hArea,?_⟩
  intro O
  let g₀:ℝ→ℂ:=fun t=>O.g (O.left+t*(O.right-O.left))
  have hMaps:MapsTo (fun t:ℝ=>O.left+t*(O.right-O.left)) (Ioo (0:ℝ) 1) (Ioo O.left O.right):=
    fun t ht=>GeneralMultibrot.ActualSmoothSubsegmentLength.actual_affine_interval_image O.lr ▸ mem_image_of_mem _ ht
  have hd:DifferentiableOn ℝ g₀ (Ioo (0:ℝ) 1):=
    O.diff.comp (by fun_prop) hMaps
  have hL:=hTest O.β O.marked g₀ (deriv g₀)
    (fun t=>(O.literal t).symm)
    (fun t ht=>(hd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt)
  exact actual_projected_gap_flow_length F π O.leaf O.lr O.diff subset_rfl O.pos O.speed hρ hL

end GeneralMultibrot.ActualALSelectedUpperMetric
