/- Reconstructed true uniform inverse-low theorem for a continuous
strip equivalence with a nonzero real deck translation. Uses a finite
compact horizontal middle cross-section, not an orientation or
boundary-reflection assumption. -/
module
public import GeneralMultibrot.ActualPrimitiveTopologicalPeripheralLift
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualPrimitiveTopologicalReverseLow
set_option maxHeartbeats 2600000

theorem actual_topological_reverse_low {h k:ℝ}(hh:0<h)(hk:0<k)
    {T R:ℂ→ℂ}{e:ℤ}(Tc:ContinuousOn T (S h))(Rc:ContinuousOn R (S k))
    (Tm:MapsTo T (S h) (S k))(Rm:MapsTo R (S k) (S h))
    (hRT:∀z∈S h,R (T z)=z)(hTR:∀z∈S k,T (R z)=z)
    (Tp:∀z∈S h,T (z+1)=T z+e)
    (Tlow:∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η):
    ∀η>0,∃δ>0,∀w∈S k,w.im<δ→(R w).im<η:=by
  intro η hη
  let s:=min η h/2
  have hs:0<s:=half_pos (lt_min hη hh)
  have hsh:s<h:=(half_lt_self (lt_min hη hh)).trans_le (min_le_right _ _)
  have hsη:s<η:=(half_lt_self (lt_min hη hh)).trans_le (min_le_left _ _)
  let g:ℝ→ℂ:=fun x=>(x:ℂ)+(s:ℂ)*I
  have hg:Continuous g:=by dsimp[g];fun_prop
  have hgM:MapsTo g (Icc (0:ℝ) 1) (S h):=by intro x hx;simpa[g,S,hs,hsh]
  obtain ⟨x,hx,hMin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (continuous_im.comp_continuousOn (Tc.comp hg.continuousOn hgM))
  let b:ℝ:=(T (g x)).im
  have hb:0<b:=(Tm (hgM hx)).1
  let δ:=min b k/2
  have hδ:0<δ:=half_pos (lt_min hb hk)
  have hδb:δ<b:=(half_lt_self (lt_min hb hk)).trans_le (min_le_left _ _)
  have hδk:δ<k:=(half_lt_self (lt_min hb hk)).trans_le (min_le_right _ _)
  have hSub:S δ⊆S k:=fun z hz=>⟨hz.1,hz.2.trans hδk⟩
  have hAvoid:∀w∈S δ,(R w).im≠s:=by
    intro w hw he
    let z:=R w
    have hz:z∈S h:=Rm (hSub hw)
    let n:ℤ:=⌊z.re⌋
    let u:ℝ:=z.re-(n:ℝ)
    have hu:u∈Icc (0:ℝ) 1:=⟨Int.fract_nonneg z.re,(Int.fract_lt_one z.re).le⟩
    have hShift:g u+(n:ℂ)=z:=by
      apply Complex.ext
      · simp[g,u]
      · simpa[g,z] using he.symm
    have hTi:=actual_peripheral_lift_int_shift Tp (g u) (hgM hu) n
    rw[hShift,hTR w (hSub hw)] at hTi
    have hTIm:=congrArg Complex.im hTi
    simp at hTIm
    have hB:b≤(T (g u)).im:=hMin hu
    linarith[hw.2]
  obtain ⟨r,hr,hLow⟩:=Tlow δ hδ
  let t:=min r s/2
  have ht:0<t:=half_pos (lt_min hr hs)
  have htr:t<r:=(half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hts:t<s:=(half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  let z:ℂ:=(t:ℂ)*I
  have hz:z∈S h:=by simp[z,S,ht,hts.trans hsh]
  have hW:T z∈S δ:=⟨(Tm hz).1,hLow _ hz (by simpa[z] using htr)⟩
  refine ⟨δ,hδ,?_⟩
  intro w hw hwi
  have hw':w∈S δ:=⟨hw.1,hwi⟩
  have hBase:(R (T z)).im<s:=by rw[hRT _ hz];simpa[z] using hts
  by_contra! hBad
  have hOrder:s≤(R w).im:=hsη.le.trans hBad
  obtain ⟨v,hv,he⟩:=(convex_S δ).isPreconnected.intermediate_value hW hw'
    (continuous_im.comp_continuousOn (Rc.mono hSub))
    (show s∈Icc (R (T z)).im (R w).im from ⟨hBase.le,hOrder⟩)
  exact hAvoid v hv he
end GeneralMultibrot.ActualPrimitiveTopologicalReverseLow
