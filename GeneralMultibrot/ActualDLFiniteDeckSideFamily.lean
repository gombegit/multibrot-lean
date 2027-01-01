/-
The actual side selected by DL5 can have an arbitrary integer deck
translate. The physical cover has genuine period D, so reduce it
modulo D and charge only the finite D residue classes. All widths
still refer to the physical projected paths, not independent
coordinate rectangles.
-/
module
public import GeneralMultibrot.ActualDLArcLiftSideWidth
public import GeneralMultibrot.ActualDLVerifiedRecordGain
public import GeneralMultibrot.ActualDLReturnArcLift

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLOrderedStrip
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.ActualDLVerifiedRecordGain
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Every actual integer multiple of the true deck period is a
physical period on the strip. -/
lemma actual_projection_deck_multiple {h:ℝ}{P:ℂ→ℂ}{D:ℕ}
    (hPer:∀z∈S h,P (z+(D:ℂ))=P z):
    ∀n:ℤ,∀z∈S h,P (z+((n*(D:ℤ):ℤ):ℂ))=P z:=by
  intro n
  induction n using Int.induction_on with
  | zero=>intro z hz;simp
  | succ k ih=>
    intro z hz
    have hz':z+(((k:ℤ)*(D:ℤ):ℤ):ℂ)∈S h:=CanonicalIdeal.add_mem hz _
    have he:z+((((k:ℤ)+1)*(D:ℤ):ℤ):ℂ)=
        z+(((k:ℤ)*(D:ℤ):ℤ):ℂ)+(D:ℂ):=by push_cast;ring
    rw [he,hPer _ hz',ih _ hz]
  | pred k ih=>
    intro z hz
    have hz':z+((((-(k:ℤ)-1)*(D:ℤ)):ℤ):ℂ)∈S h:=CanonicalIdeal.add_mem hz _
    have he:z+((((-(k:ℤ)-1)*(D:ℤ)):ℤ):ℂ)+(D:ℂ)=
        z+(((-(k:ℤ))*(D:ℤ):ℤ):ℂ):=by push_cast;ring
    rw [←hPer _ hz',he,ih _ hz]

/-- The same actual ArcLift is a witness in the uniquely reduced
integer deck class. No change of the lift's real marks or span. -/
theorem actual_arc_lift_deck_residue {h u v:ℝ}{P:ℂ→ℂ}
    (Pd:DifferentiableOn ℂ P (S h)){D m:ℕ}(hD:0<D)
    (hPer:∀z∈S h,P (z+(D:ℂ))=P z)
    {γ:Curve Ipar ℂ}{j:ℤ}(A:ArcLift (shiftProj_diff Pd j) u v m γ):
    ∃i:Fin D,Nonempty (ArcLift (shiftProj_diff Pd (i.val:ℤ)) u v m γ):=by
  let r:=j%(D:ℤ)
  have hr:0≤r:=Int.emod_nonneg _ (by omega)
  have hrD:r<(D:ℤ):=Int.emod_lt_of_pos _ (by omega)
  let i:Fin D:=⟨r.toNat,by omega⟩
  have hi:(i.val:ℤ)=r:=Int.toNat_of_nonneg hr
  have hJ:j=r+(j/(D:ℤ))*(D:ℤ):=by
    simpa [r,Int.mul_comm] using (Int.emod_add_ediv_mul j (D:ℤ)).symm
  have hEq:EqOn (shiftProj P j ∘ A.g) (shiftProj P (i.val:ℤ) ∘ A.g) Ipar:=by
    intro t ht
    have hZ:A.g t+r∈S h:=CanonicalIdeal.add_mem (A.gm ht) r
    have he:A.g t+(j:ℂ)=A.g t+(r:ℂ)+(((j/(D:ℤ))*(D:ℤ):ℤ):ℂ):=by
      have hC:=congrArg (fun x:ℤ=>(x:ℂ)) hJ
      push_cast at hC ⊢
      linear_combination hC
    change P (A.g t+(j:ℂ))=P (A.g t+((i.val:ℤ):ℂ))
    rw [he,actual_projection_deck_multiple hPer (j/(D:ℤ)) _ hZ,hi]
  exact ⟨i,⟨⟨A.g,A.gd,A.gm,A.eq_curve.trans (smoothCurve_eqOn hEq),A.x,A.y,A.lx,A.ry,
    A.span,A.start,A.finish⟩⟩⟩

def anyDeckSideFamily {h:ℝ}{P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P (S h))
    (u v:ℝ)(m:ℕ):Set (Curve Ipar ℂ):=
  {γ|∃j:ℤ,Nonempty (ArcLift (shiftProj_diff Pd j) u v m γ)}

/-- Actual finite-residue width estimate on every possible selected
integer lift of one true physical target side. -/
theorem actual_any_deck_side_budget {h u v W M:ℝ}{P Q q:ℂ→ℂ}{X Y:ℝ→ℝ}
    (H:WaveRect h u v W Q q X Y)(hM:0≤M){D Dmax m:ℕ}(hD:0<D)(hDm:D≤Dmax)
    (hWave:W≤2*(Dmax:ℝ)*M+24*(m:ℝ)+52)
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)
    (hPer:∀z∈S h,P (z+(D:ℂ))=P z):
    width volume (anyDeckSideFamily Pd u v m)≤ENNReal.ofReal
      ((Dmax:ℝ)*sideConstant Dmax m*(M+1)):=by
  let F:Fin D→Set (Curve Ipar ℂ):=fun i=>{γ|Nonempty
    (ArcLift (shiftProj_diff Pd (i.val:ℤ)) u v m γ)}
  have hSub:anyDeckSideFamily Pd u v m⊆⋃i,F i:=by
    rintro γ ⟨j,⟨A⟩⟩
    obtain ⟨i,hi⟩:=actual_arc_lift_deck_residue Pd hD hPer A
    exact mem_iUnion.2 ⟨i,hi⟩
  have hEach:∀i,width volume (F i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)):=fun i=>
    actual_arc_lift_side_budget H hM hWave (shiftProj_diff Pd (i.val:ℤ))
      (shiftProj_ne Pd Pn (i.val:ℤ)) (F i) (fun _ h=>h)
  have hSum:=actual_width_finite_iUnion_le volume F
  have hPos:0≤sideConstant Dmax m*(M+1):=
    mul_nonneg (sideConstant_pos Dmax m).le (by linarith)
  have hBound:width volume (⋃i,F i)≤ENNReal.ofReal ((D:ℝ)*(sideConstant Dmax m*(M+1))):=by
    refine hSum.trans ((Finset.sum_le_sum fun i _=>hEach i).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  have hD':(D:ℝ)≤Dmax:=by exact_mod_cast hDm
  refine (actual_width_mono hSub).trans
    (hBound.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hD' hPos

/-- Exact finite registry on the same physical target side. Unlike
the summed estimate, this preserves the original per-side constant
by keeping the deck residues as separate finite classes. -/
theorem actual_deck_side_registry {h u v W M:ℝ}{P Q q:ℂ→ℂ}{X Y:ℝ→ℝ}
    (H:WaveRect h u v W Q q X Y)(hM:0≤M){D Dmax m:ℕ}(hD:0<D)
    (hWave:W≤2*(Dmax:ℝ)*M+24*(m:ℝ)+52)
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)
    (hPer:∀z∈S h,P (z+(D:ℂ))=P z):
    ∃F:Fin D→Set (Curve Ipar ℂ),
      (∀i,width volume (F i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      anyDeckSideFamily Pd u v m⊆⋃i,F i:=by
  let F:Fin D→Set (Curve Ipar ℂ):=fun i=>{γ|Nonempty
    (ArcLift (shiftProj_diff Pd (i.val:ℤ)) u v m γ)}
  refine ⟨F,fun i=>actual_arc_lift_side_budget H hM hWave (shiftProj_diff Pd (i.val:ℤ))
    (shiftProj_ne Pd Pn (i.val:ℤ)) (F i) (fun _ h=>h),?_⟩
  rintro γ ⟨j,⟨A⟩⟩
  obtain ⟨i,hi⟩:=actual_arc_lift_deck_residue Pd hD hPer A
  exact mem_iUnion.2 ⟨i,hi⟩

end GeneralMultibrot.ActualDLRealAttachment
