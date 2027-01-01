/- Genuine 2-parameter point-configuration motion, normalized at the
base corner (1,0). The ambient extension is obtained by the actual
finite compactly-supported point moves, not an isotopy extension
assumption. Reconstructed draft, kernel check pending. -/
module
public import GeneralMultibrot.ActualPrimitiveConfigurationMotionFull
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualPrimitiveConfigurationMotionFull
namespace GeneralMultibrot.ActualPrimitiveSquareConfigurationMotion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
local notation "I" => unitInterval
local notation "B" => I × I

def interp(p:B×I):B:=
  (⟨(1-p.2:ℝ)+(p.2:ℝ)*(p.1.1:ℝ),by
    have ht:=p.2.2;have hs:=p.1.1.2
    constructor
    · exact add_nonneg (sub_nonneg.2 ht.2) (mul_nonneg ht.1 hs.1)
    · nlinarith[mul_le_mul_of_nonneg_left hs.2 ht.1]⟩,
   ⟨(p.2:ℝ)*(p.1.2:ℝ),by
    refine ⟨mul_nonneg p.2.2.1 p.1.2.2.1,?_⟩
    exact (mul_le_mul_of_nonneg_left p.1.2.2.2 p.2.2.1).trans (by simpa using p.2.2.2)⟩)

theorem interp_cont:Continuous interp:=by
  unfold interp
  exact ((by fun_prop : Continuous (fun p:B×I=>(1-(p.2:ℝ))+(p.2:ℝ)*(p.1.1:ℝ))).subtype_mk _).prodMk
    ((by fun_prop : Continuous (fun p:B×I=>(p.2:ℝ)*(p.1.2:ℝ))).subtype_mk _)
theorem interp_zero(b:B):interp (b,0)=((1:I),(0:I)):=by
  apply Prod.ext <;> apply Subtype.ext <;> simp[interp]
theorem interp_one(b:B):interp (b,1)=b:=by
  apply Prod.ext <;> apply Subtype.ext <;> simp[interp]
theorem interp_base(t:I):interp (((1:I),(0:I)),t)=((1:I),(0:I)):=by
  apply Prod.ext <;> apply Subtype.ext <;> simp[interp]

theorem actual_square_configuration_motion {n:ℕ}(y:B→Fin n→ℂ)
    (hy:∀i,Continuous (fun b=>y b i))(hI:∀b,Injective (y b)):
    ∃(H J:B × ℂ→ℂ)(R:ℝ),0<R∧Continuous H∧Continuous J∧
      (∀b z,J (b,H (b,z))=z)∧(∀b z,H (b,J (b,z))=z)∧
      (∀b i,H (b,y ((1:I),(0:I)) i)=y b i)∧
      (∀z,H (((1:I),(0:I)),z)=z)∧
      (∀b z,R≤‖z‖→H (b,z)=z∧J (b,z)=z):=by
  let a:B×I→Fin n→ℂ:=y∘interp
  have ha(i:Fin n):Continuous (fun q=>a q i):=(hy i).comp interp_cont
  have hAi(q:B×I):Injective (a q):=hI (interp q)
  have hBase(t:I)(i:Fin n):a (((1:I),(0:I)),t) i=a (((1:I),(0:I)),(0:I)) i:=by
    simp[a,interp_base,interp_zero]
  obtain ⟨H,J,R,hR,hH,hJ,hInv,hInv',hMarks,h0,hFar⟩:=
    actual_joint_compact_configuration_motion a ha hAi ((1:I),(0:I)) hBase
  refine ⟨H,J,R,hR,hH,hJ,hInv,hInv',?_,h0,hFar⟩
  intro b i
  simpa[a,interp_zero,interp_one] using hMarks b i

end GeneralMultibrot.ActualPrimitiveSquareConfigurationMotion
