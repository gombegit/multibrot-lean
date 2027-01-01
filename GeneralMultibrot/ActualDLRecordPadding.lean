/-
Uniform local mark budgets from finitely many actual geometric
side families: pad with only empty families. This allows the
actual physical side count and local return degree to vary within
fixed degree/bounded-relative-period census bounds. No extra
nonempty arcs or scalar estimates are introduced.
-/
module
public import GeneralMultibrot.ActualDLVerifiedRecordGain

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.ActualDLVerifiedRecordGain
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1100000
local notation "Ipar" => Ioo (0:ℝ) 1

lemma actual_empty_physical_curve_width:
    width volume (∅:Set (Curve Ipar ℂ))=0:=by
  apply le_antisymm ?_ bot_le
  have hA:admissible (∅:Set (Curve Ipar ℂ)) (fun _=>0):=⟨measurable_const,by simp⟩
  exact (width_le_area hA (ν:=volume)).trans_eq (by simp)

theorem actual_verified_record_padding {R M δ V V':ℝ}{N₀ N D₀ D m₀ m:ℕ}
    (hM:0≤M)(hN:N₀≤N)(hD:D₀≤D)(hm:m₀≤m)(hV:V≤V')
    (T:VerifiedRecordData R M δ N₀ D₀ m₀ V):
    Nonempty (VerifiedRecordData R M δ N D m V'):=by
  let F:Fin N→Set (Curve Ipar ℂ):=fun i=>if hi:i.val<N₀ then T.sides ⟨i.val,hi⟩ else ∅
  have hUnion:(⋃i,F i)=⋃i,T.sides i:=by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      by_cases h:i.val<N₀
      · exact mem_iUnion.mpr ⟨⟨i.val,h⟩,by simpa [F,h] using hi⟩
      · exfalso;simpa [F,h] using hi
    · intro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      let j:Fin N:=⟨i.val,i.isLt.trans_le hN⟩
      exact mem_iUnion.mpr ⟨j,by simpa [F,j,i.isLt] using hi⟩
  have hNum:sideConstant D₀ m₀*(M+1)≤sideConstant D m*(M+1):=by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    unfold sideConstant
    have hd:(D₀:ℝ)≤D:=by exact_mod_cast hD
    have ht:(m₀:ℝ)≤m:=by exact_mod_cast hm
    linarith
  have hSides:∀i,width volume (F i)≤ENNReal.ofReal (sideConstant D m*(M+1)):=by
    intro i
    by_cases hi:i.val<N₀
    · simpa [F,hi] using (T.sideData ⟨i.val,hi⟩).trans (ENNReal.ofReal_le_ofReal hNum)
    · simp [F,hi,actual_empty_physical_curve_width]
  refine ⟨⟨T.U,T.Q,T.q,T.rect,T.Γ,T.G,T.large,T.paths,T.C,F,hSides,
    T.crossing.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hV (by linarith))),?_⟩⟩
  intro γ hγ
  obtain ⟨ℓ,hℓ,hSub⟩:=T.prior γ hγ
  exact ⟨ℓ,by rw [hUnion];exact hℓ,hSub⟩

end GeneralMultibrot.ActualDLRealAttachment
