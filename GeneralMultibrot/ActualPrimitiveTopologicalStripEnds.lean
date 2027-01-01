/- Reconstructed uniform upper ideal-end transport for a true
continuous signed peripheral strip equivalence. No reflection or
analytic regularity premise. -/
module
public import GeneralMultibrot.CanonicalActualPeripheralUpperEnd
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip (shifted_fundamental)
namespace GeneralMultibrot.ActualPrimitiveTopologicalStripEnds
set_option maxHeartbeats 2400000
/-- The genuine upper-end map is uniform without a physical boundary
extension: the inverse image of a compact fundamental middle
rectangle is bounded strictly below the upper ideal axis. -/
theorem actual_topological_peripheral_upper_uniform {h k : ℝ} (hh : 0<h) {T R : ℂ→ℂ}
    {e : ℤ} (he : e≠0) (Rc : ContinuousOn R (S k))
    (Tm : MapsTo T (S h) (S k)) (Rm : MapsTo R (S k) (S h))
    (hRT : ∀ z∈S h,R (T z)=z) (hTR : ∀ z∈S k,T (R z)=z)
    (Tp : ∀ z∈S h,T (z+1)=T z+e)
    (Rlow : ∀ ε>0,∃ δ>0,∀ z∈S k,z.im<δ→(R z).im<ε) :
    ∀ η>0,∃ δ>0,∀ z∈S h,h-δ<z.im→k-η<(T z).im := by
  intro η hη
  by_cases hkη : k≤η
  · exact ⟨h,hh,fun z hz _=>by linarith [(Tm hz).1]⟩
  have hkη' : 0<k-η := sub_pos.mpr (lt_of_not_ge hkη)
  let E:ℤ:=|e|
  have hE:0<E:=abs_pos.2 he
  have her:(0:ℝ)<E:=by exact_mod_cast hE
  have hSign:E=e∨E=-e:=by exact abs_choice e
  obtain ⟨r₀,hr₀,hRlow⟩ := Rlow (h/2) (half_pos hh)
  let r := min r₀ (k-η)/2
  have hr : 0<r := half_pos (lt_min hr₀ hkη')
  have hrr : r<r₀ := (half_lt_self (lt_min hr₀ hkη')).trans_le (min_le_left _ _)
  have hrk : r<k-η := (half_lt_self (lt_min hr₀ hkη')).trans_le (min_le_right _ _)
  let C : Set ℂ := Icc (0:ℝ) (E:ℝ) ×ℂ Icc r (k-η)
  have hCc : IsCompact C := isCompact_Icc.reProdIm isCompact_Icc
  have hCn : C.Nonempty := ⟨(r:ℂ)*I,mem_reProdIm.mpr ⟨by simpa using her.le,
    by simpa using hrk.le⟩⟩
  have hCk : C⊆S k := fun w hw=>⟨hr.trans_le (mem_reProdIm.mp hw).2.1,
    (mem_reProdIm.mp hw).2.2.trans_lt (by linarith)⟩
  obtain ⟨m,hm,hMax⟩ := hCc.exists_isMaxOn hCn
    (continuous_im.comp_continuousOn (Rc.mono hCk))
  have hmh : (R m).im<h := (Rm (hCk hm)).2
  let δ := min (h/2) (h-(R m).im)
  have hδ : 0<δ := lt_min (half_pos hh) (sub_pos.mpr hmh)
  have hδh : δ≤h/2 := min_le_left _ _
  have hδm : δ≤h-(R m).im := min_le_right _ _
  have hRper := actual_peripheral_reverse_deck Tm Rm hRT hTR Tp
  have hRint := actual_peripheral_reverse_int_deck hRper
  have hRabs:∀z∈S k,∀n:ℤ,(R (z+(n:ℂ)*(E:ℂ))).im=(R z).im:=by
    intro z hz n
    rcases hSign with h|h
    · rw[h]
      simpa only[add_im,intCast_im,add_zero] using congrArg Complex.im (hRint z hz n)
    · rw[h]
      have heq:z+(n:ℂ)*((-e:ℤ):ℂ)=z+((-n:ℤ):ℂ)*e:=by push_cast;ring
      rw[heq]
      simpa only[add_im,intCast_im,add_zero] using congrArg Complex.im (hRint z hz (-n))
  refine ⟨δ,hδ,?_⟩
  intro z hz hzUpper
  by_contra! hzT
  have hzTr : r≤(T z).im := by
    by_contra! he
    have h := hRlow _ (Tm hz) (he.trans hrr)
    rw [hRT _ hz] at h
    linarith
  obtain ⟨n,hn,hn'⟩ := shifted_fundamental 0 ((T z).re/E)
  let w := T z-(n:ℂ)*E
  have hwk : w∈S k := by simpa [w,S] using Tm hz
  have hwi : w.im=(T z).im := by simp [w]
  have hwr : w.re=(T z).re-(n:ℝ)*(E:ℝ) := by simp [w,mul_re]
  have hw0 : 0≤w.re := by
    rw [hwr]
    have h := (le_div_iff₀ her).mp (by simpa using hn : (n:ℝ)≤(T z).re/E)
    linarith
  have hwe : w.re≤(E:ℝ) := by
    push_cast at hn'
    have h := (div_lt_iff₀ her).mp (by simpa using hn' : (T z).re/E<(n:ℝ)+1)
    rw [hwr]
    linarith
  have hwC : w∈C := mem_reProdIm.mpr ⟨⟨hw0,hwe⟩,by rw [hwi];exact ⟨hzTr,hzT⟩⟩
  have hIm := hRabs w hwk n
  rw [show w+(n:ℂ)*E=T z by dsimp [w];ring,hRT _ hz] at hIm
  have hB := hMax hwC
  change (R w).im≤(R m).im at hB
  linarith


end GeneralMultibrot.ActualPrimitiveTopologicalStripEnds
