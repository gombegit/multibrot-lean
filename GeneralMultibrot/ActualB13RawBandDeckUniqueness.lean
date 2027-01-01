/- SOURCE ONLY. No nonzero deck period can be lost by an
actual ordinary-return inverse on the UNIVERSAL disk. A
full degree-d return lift and one low-strip inverse identity
suffice. Global injectivity of G is neither assumed nor needed. -/
module
public import GeneralMultibrot.ActualB13PartialRankCapPinnedRectangle
public import GeneralMultibrot.ActualRawBandCalibratedInverse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualCircleEnergySeparation (ActualLiftedEnd)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 4200000

def actual_deck_translate {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)(k:ℤ)(z:ℂ):ℂ:=
  L.T' (L.T z+k)

theorem actual_deck_translate_maps {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)(k:ℤ):
    MapsTo (actual_deck_translate L k) 𝔻 𝔻:=fun z hz=>L.maps' (add_mem (L.maps hz) k)

theorem actual_deck_translate_diff {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)(k:ℤ):
    DifferentiableOn ℂ (actual_deck_translate L k) 𝔻:=
  L.diff'.comp (L.diff.add_const _) (fun z hz=>add_mem (L.maps hz) k)

theorem actual_deck_translate_add {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    (a b:ℤ){z:ℂ}(hz:z∈𝔻):
    actual_deck_translate L a (actual_deck_translate L b z)=actual_deck_translate L (a+b) z:=by
  rw[actual_deck_translate,actual_deck_translate,actual_deck_translate,
    L.right _ (add_mem (L.maps hz) b),Int.cast_add]
  congr 1
  ring

theorem actual_deck_translate_zero {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    {z:ℂ}(hz:z∈𝔻):actual_deck_translate L 0 z=z:=by
  simpa[actual_deck_translate] using L.left z hz

theorem actual_deck_translate_free {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    {z:ℂ}(hz:z∈𝔻){k:ℤ}(h:actual_deck_translate L k z=z):k=0:=by
  have e:=congrArg L.T h
  rw[actual_deck_translate,L.right _ (add_mem (L.maps hz) k)] at e
  have hK:(k:ℂ)=0:=by linear_combination e
  exact_mod_cast hK

theorem actual_ordinary_based_inverse_no_deck_period
    {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    {d:ℕ}{r:ℝ}{ε:ℝ}{G σ R:ℂ→ℂ}
    (hσ:MapsTo σ (S r) 𝔻)(hR:MapsTo R (S ε) (S r))
    (hσp:∀z∈S r,∀k:ℤ,σ (z+k)=actual_deck_translate L k (σ z))
    (hRp:∀z∈S ε,∀k:ℤ,R (z+k)=R z+((d:ℤ)*k:ℤ))
    (hInv:∀z∈S ε,G (σ (R z))=σ z)
    (hSub:S ε⊆S r){z₀:ℂ}(hz₀:z₀∈S ε)
    {m:ℤ}(hPeriod:EqOn (G∘actual_deck_translate L m) G 𝔻):m=0:=by
  have hShift:∀n:ℕ,EqOn (G∘actual_deck_translate L ((n:ℤ)*m)) G 𝔻:=by
    intro n
    induction n with
    | zero=>
      intro z hz
      simp only[Nat.cast_zero,zero_mul,Function.comp_apply]
      rw[actual_deck_translate_zero L hz]
    | succ n ih=>
      intro z hz
      have hE:((n+1:ℕ):ℤ)*m=m+(n:ℤ)*m:=by push_cast;ring
      change G (actual_deck_translate L ((n.succ:ℤ)*m) z)=G z
      rw[show (n.succ:ℤ)*m=m+(n:ℤ)*m from hE,←actual_deck_translate_add L _ _ hz]
      exact (hPeriod (actual_deck_translate_maps L _ hz)).trans (ih hz)
  have hZ:=hσ (hR hz₀)
  have he:G (actual_deck_translate L ((d:ℤ)*m) (σ (R z₀)))=G (σ (R z₀)):=hShift d hZ
  have hT:z₀+m∈S ε:=add_mem hz₀ m
  rw[←hσp _ (hR hz₀) ((d:ℤ)*m),←hRp _ hz₀ m,hInv _ hT,hInv _ hz₀,
    hσp _ (hSub hz₀) m] at he
  exact actual_deck_translate_free L (hσ (hSub hz₀)) he

/-- If the same returned rectangle yields the same disk-valued
inverse via two integer translates, they are the same integer.
The returned A-ray tends to the actual pin 0, never hits 0
eventually, and supplies the accumulation point for identity. -/
theorem actual_ordinary_rank_deck_unique
    {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    {d:ℕ}{r ε:ℝ}{G σ R:ℂ→ℂ}
    (hG:DifferentiableOn ℂ G 𝔻)
    (hσ:MapsTo σ (S r) 𝔻)(hR:MapsTo R (S ε) (S r))
    (hσp:∀z∈S r,∀k:ℤ,σ (z+k)=actual_deck_translate L k (σ z))
    (hRp:∀z∈S ε,∀k:ℤ,R (z+k)=R z+((d:ℤ)*k:ℤ))
    (hInv:∀z∈S ε,G (σ (R z))=σ z)(hSub:S ε⊆S r)
    {z₀:ℂ}(hz₀:z₀∈S ε){f:ℝ→ℂ}
    (hf:Tendsto f (𝓝[>]0) (𝓝 0))
    (hfD:∀ᶠ t in 𝓝[>]0,f t∈𝔻)
    (hfNe:∀ᶠ t in 𝓝[>]0,f t≠0)
    {a b:ℤ}
    (he:∀ᶠ t in 𝓝[>]0,G (actual_deck_translate L a (f t))=
      G (actual_deck_translate L b (f t))):a=b:=by
  let A:=G∘actual_deck_translate L a
  let B:=G∘actual_deck_translate L b
  have hA:DifferentiableOn ℂ A 𝔻:=hG.comp (actual_deck_translate_diff L a) (actual_deck_translate_maps L a)
  have hB:DifferentiableOn ℂ B 𝔻:=hG.comp (actual_deck_translate_diff L b) (actual_deck_translate_maps L b)
  have hf':Tendsto f (𝓝[>]0) (𝓝[≠] (0:ℂ)):=tendsto_nhdsWithin_iff.2 ⟨hf,hfNe⟩
  have hEq:EqOn A B 𝔻:=(hA.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hB.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self one_pos)
      (hf'.frequently he.frequently)
  have hPeriod:EqOn (G∘actual_deck_translate L (a-b)) G 𝔻:=by
    intro z hz
    have hZ:=actual_deck_translate_maps L (-b) hz
    have e:=hEq hZ
    change G (actual_deck_translate L a (actual_deck_translate L (-b) z))=
      G (actual_deck_translate L b (actual_deck_translate L (-b) z)) at e
    rw[actual_deck_translate_add L _ _ hz,actual_deck_translate_add L _ _ hz,
      show a+ -b=a-b from by ring,show b+ -b=0 from by ring,actual_deck_translate_zero L hz] at e
    exact e
  exact sub_eq_zero.1 (actual_ordinary_based_inverse_no_deck_period L hσ hR hσp hRp hInv hSub hz₀ hPeriod)

end GeneralMultibrot.ActualNormalizedFilledEnd
