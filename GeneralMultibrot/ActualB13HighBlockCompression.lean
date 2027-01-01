/-  When B10 groups l genuine levels into one Side step,
compress only its high connectors. Their full unwrapped angles
lie in the convex high strip. The physical low rank word is
retained in its exact order. -/
module
public import GeneralMultibrot.ActualB13ReferenceArmTransport
public import GeneralMultibrot.ActualB13BranchedMetricOmegaReference
public import GeneralMultibrot.ActualB13PhysicalOmegaStep
@[expose] public section
noncomputable section
open Set Metric Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 4000000

theorem actual_two_high_connectors_compress
    {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {δ:ℝ}(hδ:0<δ)(u v w:ℝ×ℝ)(hu:δ≤u.1)(hv:δ≤v.1)(hw:δ≤w.1):
    Lnd (positivePostcritical d c)ᶜ
      (join (actualDirectHighAccessBridge hd c u.2 v.2 u.1 v.1)
        (actualDirectHighAccessBridge hd c v.2 w.2 v.1 w.1))
      (actualDirectHighAccessBridge hd c u.2 w.2 u.1 w.1):=by
  let V: Set ℂ:={z|δ≤z.re}
  let Φ:ℂ→ℂ:=fun z=>directPhysicalStrip hd c (z.re,z.im)
  let z:ℝ×ℝ→ℂ:=fun r=>(r.1:ℂ)+(r.2:ℂ)*I
  let g:ℝ×ℝ→ℝ×ℝ→ℝ→ℂ:=fun r s t=>(1-t:ℝ)•z r+t•z s
  have hz(r:ℝ×ℝ)(hr:δ≤r.1):z r∈V:=by simpa[V,z] using hr
  have hV:Convex ℝ V:=by
    intro x hx y hy a b ha hb hab
    have hax:=mul_le_mul_of_nonneg_left hx ha
    have hby:=mul_le_mul_of_nonneg_left hy hb
    change δ≤(a•x+b•y).re
    simp only[add_re,real_smul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    nlinarith
  have hΦ:ContinuousOn Φ V:=
    (continuousOn_directPhysicalStrip hd hc).comp
      (show Continuous (fun z:ℂ=>(z.re,z.im)) by fun_prop).continuousOn
      (fun x hx=>hδ.trans_le hx)
  have hMap:MapsTo Φ V (positivePostcritical d c)ᶜ:=by
    intro x hx hBad
    have h0:=greenPotential_zero_of_mem_filled hd
      (actual_positive_postcritical_in_filled hd hc hBad)
    change greenPotential d c (directPhysicalStrip hd c (x.re,x.im))=0 at h0
    rw[directPhysicalStrip_green hd hc (hδ.trans_le hx)] at h0
    exact (hδ.trans_le hx).ne' h0
  have hG(r s:ℝ×ℝ)(hr:δ≤r.1)(hs:δ≤s.1):FullPath V (z r) (z s) (g r s):=by
    refine ⟨by dsimp[g];fun_prop,?_,by simp[g],by simp[g]⟩
    intro t ht
    exact hV (hz r hr) (hz s hs) (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hE(r s:ℝ×ℝ):Φ∘g r s=actualDirectHighAccessBridge hd c r.2 s.2 r.1 s.1:=by
    funext t
    simp[Φ,g,z,actualDirectHighAccessBridge,Complex.real_smul,mul_re,mul_im]
  have H:=actual_convex_projection_class hV hΦ hMap
    ((hG u v hu hv).cat (hG v w hv hw)) (hG u w hu hw)
  simpa only[comp_join_eq,hE] using H

/-- One full high join and one actual low bridge at each fine step.
Move all high joins to the beginning, compressing their real
unwrapped coordinates; the low word remains the original
right-ordered sequence of ranks. -/
theorem actual_high_low_block_compression
    {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d){δ:ℝ}(hδ:0<δ)
    (L:ℕ)(z:ℕ→ℝ×ℝ)(x:ℕ→ℂ)
    (hz:∀t≤L,δ≤(z t).1)
    (base:ℝ→ℂ)(β:ℕ→ℝ→ℂ)
    (hBase:FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (z 0)) (x 0) base)
    (hBeta:∀t<L,FullPath (positivePostcritical d c)ᶜ (x t) (x (t+1)) (β t)):
    let Hi:=fun t=>actualDirectHighAccessBridge hd c (z (t+1)).2 (z t).2 (z (t+1)).1 (z t).1
    let Ref:=fun t=>branchedLiteralReference (fun _ _=>0) (fun _=>base) (fun n _=>Hi n) (fun n _=>β n) t 0
    let Low:=appendLiteralPath base β
    ∀t≤L,Lnd (positivePostcritical d c)ᶜ (Ref t)
      (join (actualDirectHighAccessBridge hd c (z t).2 (z 0).2 (z t).1 (z 0).1) (Low t)):=by
  intro Hi Ref Low
  let O:=(positivePostcritical d c)ᶜ
  have hH(u v:ℝ×ℝ)(hu:δ≤u.1)(hv:δ≤v.1):
      FullPath O (directPhysicalStrip hd c u) (directPhysicalStrip hd c v)
        (actualDirectHighAccessBridge hd c u.2 v.2 u.1 v.1):=
    (actual_high_join_path hd hc hδ hu hv).mono inter_subset_right
  have hLow:∀t≤L,FullPath O (directPhysicalStrip hd c (z 0)) (x t) (Low t):=by
    intro t
    induction t with
    | zero=>intro ht;exact hBase
    | succ t ih=>intro ht;exact (ih (by omega)).cat (hBeta t (by omega))
  intro t
  induction t with
  | zero=>
    intro ht
    have he:actualDirectHighAccessBridge hd c (z 0).2 (z 0).2 (z 0).1 (z 0).1=
        fun _=>directPhysicalStrip hd c (z 0):=by
      funext w
      rw[actualDirectHighAccessBridge]
      apply congrArg (directPhysicalStrip hd c)
      apply Prod.ext <;> dsimp <;> ring
    change Lnd O base (join (actualDirectHighAccessBridge hd c (z 0).2 (z 0).2 (z 0).1 (z 0).1) base)
    rw[he]
    exact (actual_landed_left_const hBase.asLanded).symm
  | succ t ih=>
    intro ht
    have ht':t<L:=by omega
    let H₀:=actualDirectHighAccessBridge hd c (z t).2 (z 0).2 (z t).1 (z 0).1
    let H₁:=actualDirectHighAccessBridge hd c (z (t+1)).2 (z 0).2 (z (t+1)).1 (z 0).1
    have hH₀:=hH (z t) (z 0) (hz t ht'.le) (hz 0 (Nat.zero_le _))
    have hHi:=hH (z (t+1)) (z t) (hz _ ht) (hz t ht'.le)
    have hL:=hLow t ht'.le
    have hB:=hBeta t ht'
    have hI:Lnd O (Ref t) (join H₀ (Low t)):=ih ht'.le
    have h1:=hI.cat hB.refl_class (hI.ends.2.trans ((join_one _ _).trans
      (hL.2.2.2.trans hB.2.2.1.symm)))
    have h2:=hHi.refl_class.cat h1
      (hHi.2.2.2.trans ((join_zero (Ref t) (β t)).trans
        (hI.ends.1.trans ((join_zero _ _).trans hH₀.2.2.1))).symm)
    have h3:=actual_landed_concat_assoc hH₀ hL hB.asLanded
    have h4:=hHi.refl_class.cat h3
      (hHi.2.2.2.trans ((join_zero _ _).trans ((join_zero _ _).trans hH₀.2.2.1)).symm)
    have h5:=actual_landed_concat_assoc hHi hH₀ (hL.cat hB).asLanded
    have h6:=actual_two_high_connectors_compress hd hc hδ (z (t+1)) (z t) (z 0)
      (hz _ ht) (hz t ht'.le) (hz 0 (Nat.zero_le _))
    have h7:=h6.cat (hL.cat hB).refl_class
      ((join_one _ _).trans (hH₀.2.2.2.trans ((join_zero _ _).trans hL.2.2.1).symm))
    simpa only[Ref,branchedLiteralReference,Low,appendLiteralPath,Hi,H₀,H₁] using
      h2.trans (h4.trans (h5.symm.trans h7))

end GeneralMultibrot.ActualNormalizedFilledEnd
