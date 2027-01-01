/- Actual peripheral endpoint track from a genuine ordinary free
homotopy of marked loops. Both bottom and upper loops have literal
low strip lifts. The normalizer theorem derives coincidence of the
physical labels and a true fixed-end homotopy of the endpoint track
to a low-collar path; it does not assume that conclusion. -/
module
public import GeneralMultibrot.ActualPrimitivePeripheralNormalizer
public import GeneralMultibrot.BoundedUniversalCoverCore
public import Mathlib.Topology.UnitInterval
@[expose] public section
noncomputable section
open Set Topology Filter Function Complex Metric
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.BoundedUniversalCoverCore (DCov)
open GeneralMultibrot.ActualPrimitivePeripheralNormalizer
namespace GeneralMultibrot.ActualPrimitivePeripheralSquareTrack
set_option maxHeartbeats 3000000
local notation "I₀"=>unitInterval

/-- Same exact AF-to-real-cover construction as CanonicalIdeal.AF.actual_cover,
with only the essential canonical cover dependencies imported. -/
theorem actual_AF_cover {Y:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}
    (A:AF Y N P h)(hY:IsOpen Y):IsCoveringMap A.maps.restrict:=by
  let D:DCov (S h) P Y:=⟨A.diff,A.maps,A.deriv_ne,
    fun f fd fm a ha b hb he=>A.lift _ isOpen_ball (convex_ball _ _) f fd fm a ha b hb he⟩
  exact D.isCov (isOpen_S _) hY

def blend(s:I₀)(z w:ℂ):ℂ:=(1-(s:ℝ)) • z+(s:ℝ) • w
lemma blend_zero(z w:ℂ):blend 0 z w=z:=by simp [blend]
lemma blend_one(z w:ℂ):blend 1 z w=w:=by simp [blend]
lemma blend_same(s:I₀)(z:ℂ):blend s z z=z:=by rw [blend,←add_smul];simp
lemma blend_mem {h:ℝ}{z w:ℂ}(hz:z∈S h)(hw:w∈S h)(s:I₀):blend s z w∈S h:=
  (convex_S h) hz hw (sub_nonneg.2 s.property.2) s.property.1 (by ring)

variable {ι:Type*}{Y:Set ℂ}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Y F P h)(hY:IsOpen Y)
variable (δ:ι→ℝ)(hδ:∀e,δ e≤h e)
variable {e f:ι}
variable (G:C(I₀×I₀,ℂ))(hG:∀z,G z∈Y)(hLoop:∀s:I₀,G (s,1)=G (s,0))
variable (α β:C(I₀,ℂ))(hα:∀t,α t∈S (δ e))(hβ:∀t,β t∈S (δ f))
variable (h0:∀t:I₀,G (0,t)=P e (α t))(h1:∀t:I₀,G (1,t)=P f (β t))
variable {m n:ℤ}(hm:m≠0)(hn:α 1=α 0+n)(hm':β 1=β 0+m)

include H hY hδ hG hLoop hα hβ h0 h1 hm hn hm'

/-- A literal actual square lift proves the same-end mark and exact
peripheral track. The resulting `v` stays in the actual low strip
image and has the original track endpoints, and `K` is a fixed-end
homotopy to the original physical track `s↦G(s,0)`. -/
theorem actual_peripheral_square_track:
    e=f∧∃v:C(I₀,ℂ),
      (∀s,v s∈P e ''S (δ e))∧v 0=G (0,0)∧v 1=G (1,0)∧
      ∃K:C(I₀×I₀,ℂ),(∀z,K z∈Y)∧
        (∀s:I₀,K (0,s)=G (s,0))∧(∀s:I₀,K (1,s)=v s)∧
        (∀u:I₀,K (u,0)=G (0,0))∧∀u:I₀,K (u,1)=G (1,0):=by
  letI:ContractibleSpace I₀:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI:LocallyPathConnectedSpace I₀:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  have hαW(t:I₀):α t∈S (h e):=S_mono (hδ e) (hα t)
  have hβW(t:I₀):β t∈S (h f):=S_mono (hδ f) (hβ t)
  let g:C(I₀×I₀,Y):=⟨fun z=>⟨G z,hG z⟩,G.continuous.subtype_mk _⟩
  let A:=H.af e
  have cov:=actual_AF_cover A hY
  obtain ⟨B,⟨hB0,hBP⟩,_⟩:=cov.existsUnique_continuousMap_lifts g (0,0)
    ⟨α 0,hαW 0⟩ (Subtype.ext (h0 0).symm)
  let b:I₀×I₀→ℂ:=fun z=>(B z:ℂ)
  have hbC:Continuous b:=continuous_subtype_val.comp B.continuous
  have hbW(z:I₀×I₀):b z∈S (h e):=(B z).property
  have hbP(z:I₀×I₀):P e (b z)=G z:=congrArg Subtype.val (congrFun hBP z)
  have hb0:b (0,0)=α 0:=congrArg Subtype.val hB0
  have hBottom(t:I₀):b (0,t)=α t:=by
    have hh:=A.uniq (C:=(univ:Set I₀)) (f:=fun t=>b (0,t)) (g:=α)
      isPreconnected_univ (hbC.comp (continuous_const.prodMk continuous_id)).continuousOn
      α.continuous.continuousOn (fun t _=>hbW (0,t))
      (fun t _=>(hbP (0,t)).trans (h0 t)) (mem_univ (0:I₀)) hb0
    exact hh t (mem_univ _)
  have hEnds(s:I₀):b (s,1)=b (s,0)+n:=by
    have hh:=A.uniq (C:=(univ:Set I₀)) (f:=fun s=>b (s,1)) (g:=fun s=>b (s,0)+n)
      isPreconnected_univ (hbC.comp (continuous_id.prodMk continuous_const)).continuousOn
      ((hbC.comp (continuous_id.prodMk continuous_const)).add continuous_const).continuousOn
      (fun s _=>hbW (s,1))
      (fun s _=>by rw [A.per (hbW (s,0)) n,hbP,hbP,hLoop]) (mem_univ (0:I₀))
      (by rw [hBottom,hBottom,hn])
    exact hh s (mem_univ _)
  obtain ⟨T,T',L,hT0⟩:=
    (H.af f).exists_lift (H.af e) (hβW 0) (hbW (1,0))
      ((h1 0).symm.trans (hbP (1,0)).symm)
  have hUpper(t:I₀):T (β t)=b (1,t):=by
    have hh:=A.uniq (C:=(univ:Set I₀)) (f:=fun t=>T (β t)) (g:=fun t=>b (1,t))
      isPreconnected_univ (L.d.continuousOn.comp β.continuous.continuousOn (fun t _=>hβW t))
      (hbC.comp (continuous_const.prodMk continuous_id)).continuousOn (fun t _=>L.m (hβW t))
      (fun t _=>by rw [L.c _ (hβW t),hbP,h1]) (mem_univ (0:I₀)) hT0
    exact hh t (mem_univ _)
  have hRel:T (β 0+m)=T (β 0)+n:=by rw [←hm',hUpper,hUpper,hEnds]
  obtain ⟨hef,k,hT⟩:=actual_peripheral_normalizer_at H L hm (hβW 0) hRel
  subst f
  have hLow0:b (0,0)∈S (δ e):=hb0.symm ▸ hα 0
  have hLow1:b (1,0)∈S (δ e):=by
    rw [←hUpper 0,hT _ (hβW 0)]
    exact add_mem (hβ 0) k
  let q:I₀→ℂ:=fun s=>blend s (b (0,0)) (b (1,0))
  have hqC:Continuous q:=by unfold q blend;fun_prop
  have hqL(s:I₀):q s∈S (δ e):=blend_mem hLow0 hLow1 s
  have hqW(s:I₀):q s∈S (h e):=S_mono (hδ e) (hqL s)
  let v:C(I₀,ℂ):=⟨P e∘q,A.diff.continuousOn.comp_continuous hqC hqW⟩
  have hv0:v 0=G (0,0):=by change P e (blend 0 _ _)=_;rw [blend_zero,hbP]
  have hv1:v 1=G (1,0):=by change P e (blend 1 _ _)=_;rw [blend_one,hbP]
  let c:I₀×I₀→ℂ:=fun z=>blend z.1 (b (z.2,0)) (q z.2)
  have hcC:Continuous c:=by unfold c blend;fun_prop
  have hcW(z:I₀×I₀):c z∈S (h e):=blend_mem (hbW (z.2,0)) (hqW z.2) z.1
  let K:C(I₀×I₀,ℂ):=⟨P e∘c,A.diff.continuousOn.comp_continuous hcC hcW⟩
  refine ⟨rfl,v,fun s=>⟨q s,hqL s,rfl⟩,hv0,hv1,K,fun z=>A.maps (hcW z),?_,?_,?_,?_⟩
  · intro s
    change P e (blend 0 (b (s,0)) (q s))=_
    rw [blend_zero,hbP]
  · intro s
    change P e (blend 1 (b (s,0)) (q s))=P e (q s)
    rw [blend_one]
  · intro u
    change P e (blend u (b (0,0)) (q 0))=_
    rw [show q 0=b (0,0) from blend_zero _ _,blend_same,hbP]
  · intro u
    change P e (blend u (b (1,0)) (q 1))=_
    rw [show q 1=b (1,0) from blend_one _ _,blend_same,hbP]
end GeneralMultibrot.ActualPrimitivePeripheralSquareTrack
#print axioms GeneralMultibrot.ActualPrimitivePeripheralSquareTrack.actual_peripheral_square_track
