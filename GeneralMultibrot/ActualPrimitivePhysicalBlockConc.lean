/- RECONSTRUCTED physical affine time normalization. Unverified. -/
module
public import GeneralMultibrot.ActualPrimitiveBlockRealization
@[expose] public section
noncomputable section
open Set Topology Function
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
namespace GeneralMultibrot.ActualPrimitivePhysicalBlockConc
set_option Elab.async false
set_option maxHeartbeats 1700000
local notation "I₀"=>unitInterval
def par (a b x:ℝ):I₀:=projIcc 0 1 zero_le_one ((x-a)/(b-a))
theorem par_val {a b x:ℝ}(hab:a<b)(hx:x∈Icc a b):(par a b x:ℝ)=(x-a)/(b-a):=by
  unfold par
  rw [projIcc_of_mem]
  exact ⟨div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 hab).le,
    (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right hx.2 a)⟩
theorem par_left {a b:ℝ}(hab:a<b):par a b a=0:=by
  apply Subtype.ext
  rw [par_val hab ⟨le_rfl,hab.le⟩,sub_self,zero_div]
  rfl
theorem par_right {a b:ℝ}(hab:a<b):par a b b=1:=by
  apply Subtype.ext
  rw [par_val hab ⟨hab.le,le_rfl⟩,div_self (sub_ne_zero.2 hab.ne')]
  rfl
theorem par_le {a b x y:ℝ}(hab:a<b)(hx:x∈Icc a b)(hy:y∈Icc a b)(h:x≤y):
    par a b x≤par a b y:=by
  change (par a b x:ℝ)≤(par a b y:ℝ)
  rw [par_val hab hx,par_val hab hy]
  exact div_le_div_of_nonneg_right (sub_le_sub_right h _) (sub_pos.2 hab).le
theorem par_lt {a b x y:ℝ}(hab:a<b)(hx:x∈Icc a b)(hy:y∈Icc a b)(h:x<y):
    par a b x<par a b y:=by
  change (par a b x:ℝ)<(par a b y:ℝ)
  rw [par_val hab hx,par_val hab hy]
  exact div_lt_div_of_pos_right (sub_lt_sub_right h _) (sub_pos.2 hab)
theorem affine_restrict {X:Type*}[TopologicalSpace X]{g:ℝ→X}{γ:C(I₀,X)}
    {a b x y:ℝ}(hab:a<b)(hx:x∈Icc a b)(hy:y∈Icc a b)
    (hγ:∀u:I₀,γ u=g (a+(u:ℝ)*(b-a))):
    (restrictPath γ (par a b x) (par a b y):I₀→X)=(fun u:I₀=>g (x+(u:ℝ)*(y-x))):=by
  funext u
  change γ (lerpParam (par a b x) (par a b y) u)=g (x+(u:ℝ)*(y-x))
  rw [hγ]
  congr 1
  change a+(((1-(u:ℝ))*(par a b x:ℝ)+(u:ℝ)*(par a b y:ℝ)))*(b-a)=x+(u:ℝ)*(y-x)
  rw [par_val hab hx,par_val hab hy]
  field_simp [sub_ne_zero.2 hab.ne']
  <;> ring
end GeneralMultibrot.ActualPrimitivePhysicalBlockConc
