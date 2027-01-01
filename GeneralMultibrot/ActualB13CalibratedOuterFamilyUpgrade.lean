/- Actual exterior base-change for the finite marked critical
orbit. Both comparison maps are calibrated to the SAME
Böttcher coordinates above the common reference height.
Use a straight physical positive-height connector to each
forward start (literal unwrapped real phase). -/
module
public import GeneralMultibrot.ActualB13VariableStartFamilyUpgrade
public import GeneralMultibrot.ActualB13TrueForwardAccessFromRayPt
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_high_path_in_finite_complement {d N:ℕ}(hd:2≤d)
    {c:ℂ}(hc:c∈multibrotSet d){h k A B:ℝ}(hh:0<h)(hk:0<k):
    FullPath (finitePostcritical d c N)ᶜ (directPhysicalStrip hd c (h,A))
      (directPhysicalStrip hd c (k,B)) (actualDirectHighAccessBridge hd c A B h k):=by
  let q:ℝ→ℝ×ℝ:=fun t=>((1-t)*h+t*k,(1-t)*A+t*B)
  have hPos:∀t∈I₁,0<(q t).1:=by
    intro t ht
    dsimp[q]
    by_cases he:t=0
    · simp[he,hh]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hh.le)
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm he)) hk)
  refine ⟨(continuousOn_directPhysicalStrip hd hc).comp
    (show Continuous q by dsimp[q];fun_prop).continuousOn (fun t ht=>hPos t ht),?_,?_,?_⟩
  · intro t ht hz
    have he:=greenPotential_zero_of_mem_filled hd
      (actual_positive_postcritical_in_filled hd hc (finitePostcritical_subset_positive d c N hz))
    change greenPotential d c (directPhysicalStrip hd c (q t))=0 at he
    rw[directPhysicalStrip_green hd hc (hPos t ht)] at he
    exact (hPos t ht).ne' he
  · simp[actualDirectHighAccessBridge]
  · simp[actualDirectHighAccessBridge]

theorem actual_calibrated_outer_family_upgrade {d M n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (x y:Fin n→ℂ)(hX:Injective x)(hY:Injective y)
    (hx:range x=finitePostcritical d a M)(hy:range y=finitePostcritical d b M)
    {δ H A:ℝ}(hδ:0<δ)(hH:δ≤H)
    (hK:Fin n→ℝ)(B:Fin n→ℝ)(hKδ:∀i,δ≤hK i)
    (hp:directPhysicalStrip hd a (H,A)∉range x)
    (hp':directPhysicalStrip hd b (H,A)∉range y)
    (F J:BasedComplementMap (range x)ᶜ (range y)ᶜ ⟨_,hp⟩ ⟨_,hp'⟩)
    (hF:NoWanderingDomains.SensePreserving F.F)(hJ:NoWanderingDomains.SensePreserving J.F)
    (hFx:∀i,F.F (x i)=y i)(hJx:∀i,J.F (x i)=y i)
    (hFo:∀t≥δ,∀θ,F.F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (hJo:∀t≥δ,∀θ,J.F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (g e e':Fin n→ℝ→ℂ)
    (hG:∀i,LandedPath (range x)ᶜ (directPhysicalStrip hd a (hK i,B i)) (x i) (g i))
    (hE:∀i,LandedPath (range x)ᶜ (directPhysicalStrip hd a (hK i,B i)) (x i) (e i))
    (hRef:∀i,Lnd (range y)ᶜ (F.F∘g i) (J.F∘g i))
    (hTrue:∀i,Lnd (range y)ᶜ (F.F∘e i) (e' i)):
    ∀i,Lnd (range y)ᶜ (J.F∘e i) (e' i):=by
  let sa:=fun i=>directPhysicalStrip hd a (hK i,B i)
  let sb:=fun i=>directPhysicalStrip hd b (hK i,B i)
  let r:=fun i=>actualDirectHighAccessBridge hd a A (B i) H (hK i)
  let r':=fun i=>actualDirectHighAccessBridge hd b A (B i) H (hK i)
  have hR(i:Fin n):FullPath (range x)ᶜ (directPhysicalStrip hd a (H,A)) (sa i) (r i):=by
    rw[hx]
    exact actual_high_path_in_finite_complement hd ha (hδ.trans_le hH) (hδ.trans_le (hKδ i))
  have hR'(i:Fin n):FullPath (range y)ᶜ (directPhysicalStrip hd b (H,A)) (sb i) (r' i):=by
    rw[hy]
    exact actual_high_path_in_finite_complement hd hb (hδ.trans_le hH) (hδ.trans_le (hKδ i))
  have hEq(G:ℂ→ℂ)(hGo:∀t≥δ,∀θ,G (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))(i:Fin n):
      EqOn (G∘r i) (r' i) I₁:=by
    intro t ht
    change G (directPhysicalStrip hd a ((1-t)*H+t*hK i,(1-t)*A+t*B i))=_
    apply hGo
    have h1:=mul_le_mul_of_nonneg_left hH (sub_nonneg.2 ht.2)
    have h2:=mul_le_mul_of_nonneg_left (hKδ i) ht.1
    nlinarith
  have C (G:ℂ→ℂ)(hGo:∀t≥δ,∀θ,G (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))(i:Fin n):
      Lnd (range y)ᶜ (G∘r i) (r' i):=
    (hR' i).refl_class.congr (fun _ ht=>(hEq G hGo i ht).symm) (fun _ _=>rfl)
  exact actual_variable_start_family_upgrade x y hX hY hp hp' F J hF hJ hFx hJx
    sa sb (fun i=>hFo _ (hKδ i) _) (fun i=>hJo _ (hKδ i) _) r r' hR hR'
    (C F.F hFo) (C J.F hJo) g e e' hG hE hRef hTrue

end GeneralMultibrot.ActualNormalizedFilledEnd
