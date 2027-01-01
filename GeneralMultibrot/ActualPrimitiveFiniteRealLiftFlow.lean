/- Genuine sheet-area Flow with exact repeated transverse measure transport. -/
module
public import GeneralMultibrot.ActualPrimitiveRealLiftArea
public import GeneralMultibrot.ActualPrimitivePseudoNormalizedMeasure
public import GeneralMultibrot.FoliatedRectangleFlow
public import GeneralMultibrot.PrimitiveQuantitative
@[expose] public section
section
/- Genuine real QR generalization of the actual finite holomorphic lift Flow. -/

noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualPrimitiveRealLiftArea
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePseudoRealMetric
namespace GeneralMultibrot.ActualPrimitiveFiniteRealLiftFlow
set_option maxHeartbeats 3200000
set_option Elab.async false
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {G:S→ℂ}(hG:Continuous G)(hLocal:∀z:S,∃O∈𝓝 z,InjOn G O)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ z,((B∩G ⁻¹' {z}).encard:ℝ≥0∞))
variable {m:ℕ}(X:Fin m→ℝ)(f:Fin m→ℂ→ℂ)
local notation "V"=>((Fin m×ℝ)×ℝ)

def coord (z : ((Fin m × ℝ) × ℝ)):ℂ:=(z.1.2:ℂ)+(z.2:ℂ)*Complex.I
theorem coord_continuous:Continuous (coord (m:=m)):=by unfold coord;fun_prop
def reconstruct (j:Fin m)(z:ℂ):((Fin m × ℝ) × ℝ):=((j,z.re),z.im)
theorem reconstruct_continuous (j:Fin m):Continuous (reconstruct j):=by unfold reconstruct;fun_prop
@[simp] theorem coord_reconstruct (j:Fin m)(z:ℂ):coord (reconstruct j z)=z:=Complex.re_add_im z
@[simp] theorem reconstruct_coord (z : ((Fin m × ℝ) × ℝ)):reconstruct z.1.1 (coord z)=z:=by rcases z with ⟨⟨j,x⟩,y⟩;simp [reconstruct,coord]

variable {U : Set ((Fin m × ℝ) × ℝ)}(hU:MeasurableSet U)
variable (hBox:∀z∈U,coord (m:=m) z∈Bx (X z.1.1))
variable (L:U→S)(hL:Measurable L)(hInj:Function.Injective L)
variable (hPr:∀z:U,G (L z)=f z.val.1.1 (coord z.val))
variable (hHol:∀j,DifferentiableOn ℝ (f j) (Bx (X j)))
variable {κ:ℝ}(hκ:0≤κ)(hQR:∀j z,z∈Bx (X j)→QR κ (fderiv ℝ (f j) z))

def trueSpeed (z : ((Fin m × ℝ) × ℝ)):ℝ≥0∞:=‖fderiv ℝ (f z.1.1) (coord z) I‖ₑ
theorem true_speed_measurable:Measurable (trueSpeed f):=by
  have h:Measurable (fun (z : Fin m × ℂ) =>‖fderiv ℝ (f z.1) z.2 I‖ₑ):=
    measurable_from_prod_countable_right fun j=>by
      have hEv:Continuous (fun A:ℂ→L[ℝ]ℂ=>A I):=continuous_id.clm_apply continuous_const
      exact (hEv.measurable.comp (measurable_fderiv ℝ (f j))).enorm
  exact h.comp ((measurable_fst.comp measurable_fst).prodMk coord_continuous.measurable)

def pos (z₀:S)(z : ((Fin m × ℝ) × ℝ)):S:=if hz:z∈U then L ⟨z,hz⟩ else z₀
include hU hL in
theorem pos_measurable (z₀:S):Measurable (pos L z₀):=by
  let e:U→((Fin m × ℝ) × ℝ):=Subtype.val
  have he:MeasurableEmbedding e:=MeasurableEmbedding.subtype_coe hU
  have hEq:pos L z₀=Function.extend e L (fun _=>z₀):=by
    funext z
    by_cases hz:z∈U
    · rw [pos,dif_pos hz]
      exact (he.injective.extend_apply L (fun _=>z₀) ⟨z,hz⟩).symm
    · rw [pos,dif_neg hz,Function.extend_def]
      have hNo:¬∃y:U,e y=z:=fun ⟨y,hy⟩=>hz (hy ▸ y.property)
      rw [dif_neg hNo]
  rw [hEq]
  exact he.measurable_extend hL measurable_const

def speed (U : Set ((Fin m × ℝ) × ℝ))(f:Fin m→ℂ→ℂ):((Fin m × ℝ) × ℝ)→ℝ≥0∞:=U.indicator (trueSpeed f)
include hU in
theorem speed_measurable:Measurable (speed U f):=(true_speed_measurable f).indicator hU

-- Actual chartwise change of variable, including selected Borel leaf
-- restrictions and finite sheet labels as the finite index.
include hU hBox hL hInj hPr hHol hκ hQR hG hLocal hA in
theorem actual_selected_flow_area (B:Set S)(hB:MeasurableSet B)(z₀:S):
    ∫⁻ z in (pos L z₀) ⁻¹' B,(speed U f z)^2 ∂((lm X).prod (volume.restrict (Ioo (0:ℝ) 1)))≤ENNReal.ofReal κ*AS B:=by
  let T:=U∩(pos L z₀) ⁻¹' B
  have hT:MeasurableSet T:=hU.inter (hB.preimage (pos_measurable hU L hL z₀))
  let J:Fin m→Set ℂ:=fun j=>(reconstruct j) ⁻¹' T
  have hJ(j:Fin m):MeasurableSet (J j):=hT.preimage (reconstruct_continuous j).measurable
  have hJBox(j:Fin m):J j⊆Bx (X j):=by
    intro z hz
    have hh:=hBox (reconstruct j z) hz.1
    change coord (reconstruct j z)∈Bx (X j) at hh
    rwa [coord_reconstruct] at hh
  have hInd:(fun (z : ((Fin m × ℝ) × ℝ)) =>((pos L z₀) ⁻¹' B).indicator (fun z=>(speed U f z)^2) z)=
      T.indicator (fun z=>trueSpeed f z^2):=by
    funext z
    by_cases hz:z∈U <;> by_cases hb:pos L z₀ z∈B <;>
      simp [speed,T,hz,hb,indicator_of_mem,indicator_of_notMem]
  let g:((Fin m × ℝ) × ℝ)→ℝ≥0∞:=T.indicator (fun z=>trueSpeed f z^2)
  have hg:Measurable g:=((true_speed_measurable f).pow_const 2).indicator hT
  have hIntegral:∫⁻ z,g z ∂((lm X).prod (volume.restrict (Ioo (0:ℝ) 1)))=
      ∑ j,∫⁻ z in J j,‖fderiv ℝ (f j) z I‖ₑ^2:=by
    rw [lintegral_prod _ hg.aemeasurable,lint_lm hg.lintegral_prod_right']
    apply Finset.sum_congr rfl
    intro j hj
    let v:ℂ→ℝ≥0∞:=fun z=>g (reconstruct j z)
    have hv:Measurable v:=hg.comp (reconstruct_continuous j).measurable
    have he:=box_int (x:=X j) hv
    have he1:∫⁻ x in Ioo 0 (X j),∫⁻ y in Ioo (0:ℝ) 1,g ((j,x),y)=
        ∫⁻ z in Bx (X j),v z:=by
      convert he using 3 <;> simp [v,reconstruct]
    rw [he1,←lintegral_indicator (isOpen_Bx _).measurableSet,←lintegral_indicator (hJ j)]
    apply lintegral_congr
    intro z
    by_cases hz:z∈J j
    · rw [indicator_of_mem (hJBox j hz),indicator_of_mem hz]
      change g (reconstruct j z)=_
      have hTz:reconstruct j z∈T:=hz
      change T.indicator (fun z=>trueSpeed f z^2) (reconstruct j z)=_
      rw [indicator_of_mem hTz]
      change ‖fderiv ℝ (f j) (coord (reconstruct j z)) I‖ₑ^2=_
      rw [coord_reconstruct]
    · rw [indicator_of_notMem hz]
      have hTz:reconstruct j z∉T:=hz
      by_cases hBz:z∈Bx (X j)
      · rw [indicator_of_mem hBz]
        exact indicator_of_notMem hTz _
      · exact indicator_of_notMem hBz _
  let lift:(j:Fin m)→J j→S:=fun j z=>L ⟨reconstruct j z.val,z.property.1⟩
  have hLiftM(j:Fin m):Measurable (lift j):=hL.comp (((reconstruct_continuous j).measurable.comp measurable_subtype_coe).subtype_mk)
  have hLiftI(j:Fin m):Function.Injective (lift j):=by
    intro z w he
    have hh:=congrArg (fun z:U=>coord z.val) (hInj he)
    exact Subtype.ext (by simpa [lift] using hh)
  have hLiftPr(j:Fin m)(z:J j):G (lift j z)=f j z.val:=by
    change G (L ⟨reconstruct j z.val,z.property.1⟩)=_
    rw [hPr]
    change f j (coord (reconstruct j z.val))=f j z.val
    rw [coord_reconstruct]
  have hArea(j:Fin m):∫⁻ z in J j,realJacobianDensity (f j) z=AS (range (lift j)):=
    actual_real_lift_area hG hA hLocal (hJ j)
      (fun z hz=>(hHol j).differentiableAt ((isOpen_Bx _).mem_nhds (hJBox j hz)))
      (lift j) (hLiftM j) (hLiftI j) (hLiftPr j)
  have hBound(j:Fin m):(∫⁻ z in J j,‖fderiv ℝ (f j) z I‖ₑ^2)≤ENNReal.ofReal κ*AS (range (lift j)):=by
    rw[←hArea j,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' (hJ j)
    intro z hz
    have hN:= (fderiv ℝ (f j) z).le_opNorm I
    rw[norm_I,mul_one] at hN
    have hE:‖fderiv ℝ (f j) z I‖ₑ≤‖fderiv ℝ (f j) z‖ₑ:=by
      simp only[←ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hN
    exact (pow_le_pow_left' hE 2).trans (actual_qr_norm_sq_le_jacobian hκ (hQR j z (hJBox j hz)))
  have hDis:Pairwise (Disjoint on fun j=>range (lift j)):=by
    intro j k hjk
    apply disjoint_left.2
    rintro _ ⟨z,rfl⟩ ⟨v,he⟩
    have hh:=congrArg (fun z:U=>z.val.1.1) (hInj he)
    exact hjk (by simpa [lift,reconstruct] using hh.symm)
  have hMeas(j:Fin m):MeasurableSet (range (lift j)):=by
    letI:StandardBorelSpace (J j):=(hJ j).standardBorel
    exact ((hLiftM j).measurableEmbedding (hLiftI j)).measurableSet_range
  have hSub:(⋃j,range (lift j))⊆B:=by
    rintro z hz
    obtain ⟨j,u,rfl⟩:=mem_iUnion.1 hz
    have hTz:reconstruct j u.val∈T:=u.property
    have hU':reconstruct j u.val∈U:=hTz.1
    have hB':pos L z₀ (reconstruct j u.val)∈B:=hTz.2
    simpa [pos,hU',lift] using hB'
  rw [←lintegral_indicator (hB.preimage (pos_measurable hU L hL z₀)),hInd,hIntegral]
  refine (Finset.sum_le_sum (fun j _=>hBound j)).trans ?_
  rw [←Finset.mul_sum]
  have hSum:AS (⋃j,range (lift j))=∑j,AS (range (lift j)):=by
    simpa only [Finset.mem_univ,iUnion_true] using
      (measure_biUnion_finset (μ:=AS) (s:=Finset.univ) (f:=fun j=>range (lift j))
        (fun i _ k _ hik=>hDis hik) (fun i _=>hMeas i))
  rw [←hSum]
  gcongr

include hU hBox hL hInj hPr hHol hκ hQR hG hLocal hA in
/-- The actual proof supplies the exact Flow field required by the
retained-walk Cover: true position, projection derivative, and
area-energy with the true finite QR budget κ. -/
def actualFlow (z₀:S):GeneralMultibrot.PrimitiveQuantitative.Flow (lm X) AS (ENNReal.ofReal κ) where
  pos:=pos L z₀
  speed:=speed U f
  pos_meas:=pos_measurable hU L hL z₀
  speed_meas:=speed_measurable f hU
  area_le B hB:=by
    exact actual_selected_flow_area hG hLocal hA X f hU hBox L hL hInj hPr hHol hκ hQR B hB z₀

end GeneralMultibrot.ActualPrimitiveFiniteRealLiftFlow

end
