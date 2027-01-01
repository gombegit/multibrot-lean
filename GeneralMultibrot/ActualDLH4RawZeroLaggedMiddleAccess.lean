/- The same raw (zero split) measured v and its literal
canonical proper middle provide one actual earlier embedded
physical Γ, with both simultaneous near-tail projections.
No preconstructed positive second-sewn prefix or selected new
physical path enters. -/
module
public import GeneralMultibrot.ActualDLH4RawEmbeddedTerminalAccess
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
public import GeneralMultibrot.ActualDLLaggedPhysicalRecord
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S bx_pt)
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLLaggedPhysicalRecord GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_raw_zero_lagged_middle_access
    {YR KR YT KT YA KA E B:Set ℂ}
    (R:FilledEnd YR KR)(T:FilledEnd YT KT)(I₀:NestedInclusion R T)
    (A:FilledEnd YA KA)(hYR:Disjoint YR KR)(hER:E⊆KR)(hEA:E⊆KA)(hBE:B⊆E)
    (v:ContinuousMap I ℂ)(hV:∀u:I,v u∈R.D)
    {p:ℂ}(hp:p∈B)(h0:v 0=R.H p)
    {ι κ:Type*}{YS YT':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys YS N P h)(HT:Sys YT' N' Q k)
    (a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (M:MarkedFlower HT b){x:ℝ}(hx:x∈Ioo 0 (M.R.W-2))
    (hYS:YS⊆R.D\R.H ''E)
    (Mid:LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=v∘Set.projIcc 0 1 zero_le_one) C M 0)
    (hProj:∀u∈Ipar,I₀.G (v (Set.projIcc 0 1 zero_le_one u))=
      Q b.e (M.R.Φ (linePt x u+1))):
    ∃r₀∈Ipar,∃q:ℂ,∃Γ:Path (A.H p) q,
      (∀u:I,Γ u∈A.H '' A.V)∧
      (∀u:I,0<u→Γ u∈A.D\(A.H ''E))∧
      (∀u∈Ipar,A.Q (Γ.extend u)=R.Q (P a.e ((actualProperPath Mid.β).extend (r₀*u))))∧
      (∀u∈Ipar,A.Q (Γ.extend u)=T.Q (Q b.e (M.R.Φ (linePt x (r₀*u*Mid.t)+1)))):=by
  let v' := v∘Set.projIcc 0 1 zero_le_one
  let g:ℝ→ℂ:=R.Q∘v'
  have gv:Continuous v':=v.continuous.comp continuous_projIcc
  have gV:∀u:ℝ,v' u∈R.D:=fun u=>hV _
  have gc:Continuous g:=R.Qdiff.continuousOn.comp_continuous gv (fun u=>gV u)
  have hzero:g 0=p:=by
    change R.Q (v (Set.projIcc 0 1 zero_le_one 0))=p
    rw [show Set.projIcc 0 1 zero_le_one (0:ℝ)=(0:I) from projIcc_of_mem _ (by norm_num),h0]
    exact R.QH (R.KV (hER (hBE hp)))
  have hOff:∀r∈Ipar,g (0+r*(Mid.t-0))∉E:=by
    intro r hr hbad
    have hβ: (actualProperPath Mid.β).extend r∈S (h a.e):=by
      rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
      exact Mid.β.interior _ hr
    have hM:P a.e ((actualProperPath Mid.β).extend r)=v' (0+r*(Mid.t-0)):=by
      rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
      exact Mid.middle ⟨r,hr.1.le,hr.2.le⟩ hr
    have hIn:=hYS ((HS.af a.e).maps hβ)
    rw [hM] at hIn
    exact hIn.2 (actual_H4_filled_subcompact_preimage R hYR hER ▸
      (show v' (0+r*(Mid.t-0))∈R.D∩R.Q ⁻¹'E from ⟨gV _,hbad⟩))
  have hMid:∀r∈Ipar,(R.Q∘P a.e) ((actualProperPath Mid.β).extend r)=g (0+r*(Mid.t-0)):=by
    intro r hr
    change R.Q (P a.e ((actualProperPath Mid.β).extend r))=_
    rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    exact congrArg R.Q (Mid.middle ⟨r,hr.1.le,hr.2.le⟩ hr)
  obtain ⟨r₀,hr₀,q,Γ,hEmbed,hΓ,hΓP,hrm,hrL⟩:=actual_H4_raw_embedded_terminal_access
    A hEA gc (show (0:ℝ)≤0 from le_rfl) Mid.st Mid.endLe (hzero.symm ▸ hBE hp) hOff hMid
  let Γ':Path (A.H p) q:=Γ.cast (congrArg A.H hzero.symm) rfl
  refine ⟨r₀,hr₀,q,Γ',hEmbed,hΓ,hΓP,?_⟩
  intro u hu
  have hru:r₀*u∈Ipar:=hrm hu
  have ht:0<Mid.t:=Mid.st
  have hv:r₀*u*Mid.t∈Ipar:=⟨mul_pos hru.1 ht,(mul_le_of_le_one_right hru.1.le Mid.endLe).trans_lt hru.2⟩
  have hm:=hMid _ hru
  have he:g (0+r₀*u*(Mid.t-0))=T.Q (Q b.e (M.R.Φ (linePt x (r₀*u*Mid.t)+1))):=by
    simp only [zero_add,sub_zero]
    change R.Q (v' (r₀*u*Mid.t))=_
    rw [←I₀.rel _ (gV _)]
    exact congrArg T.Q (hProj _ hv)
  exact (hΓP _ hu).trans (hm.trans he)

end GeneralMultibrot.ActualDLRealAttachment
