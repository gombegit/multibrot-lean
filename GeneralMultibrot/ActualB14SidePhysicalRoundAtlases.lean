/-  The literal Side charts give actual physical round piece
atlases at all middle and terminal levels. Child indices are
the physical residue subsets, not arbitrary selected disks. -/
module
public import GeneralMultibrot.ActualB14SidePieceBasedPacket
public import GeneralMultibrot.ActualB14SideMetricPathAvoidance
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4400000

def sideScaleChart (χ:ℂ≃ₜℂ){«λ»:ℝ}(hLambdaArg:0<«λ»):ℂ≃ₜℂ:=
  χ.trans (Homeomorph.mulLeft₀ («λ»:ℂ) (Complex.ofReal_ne_zero.2 hLambdaArg.ne'))

lemma sideScaleChart_norm (χ:ℂ≃ₜℂ){«λ»:ℝ}(hLambdaArg:0<«λ»)(z:ℂ):‖sideScaleChart χ hLambdaArg z‖=«λ»*‖χ z‖:=by
  change ‖(«λ»:ℂ)*χ z‖=«λ»*‖χ z‖
  rw[norm_mul,norm_real,Real.norm_of_nonneg hLambdaArg.le]

lemma sideScaleChart_symm_one (χ:ℂ≃ₜℂ){«λ»:ℝ}(hLambdaArg:0<«λ»):
    (sideScaleChart χ hLambdaArg).symm 1=χ.symm (1/(«λ»:ℂ)):=by
  apply (sideScaleChart χ hLambdaArg).injective
  rw[(sideScaleChart χ hLambdaArg).apply_symm_apply]
  change 1=(«λ»:ℂ)*χ (χ.symm (1/(«λ»:ℂ)))
  rw[χ.apply_symm_apply,mul_one_div_cancel (Complex.ofReal_ne_zero.2 hLambdaArg.ne')]

lemma sideChart_inverse_on_ann {χ:ℂ≃ₜℂ}{r Λ «λ»:ℝ}(hLambdaArg:1≤«λ»)(hLambdaArgΛ:«λ»≤Λ)
    (hHol:DifferentiableOn ℂ χ {z|1/r<Λ*‖χ z‖∧‖χ z‖<r}):
    DifferentiableOn ℂ (sideScaleChart χ (zero_lt_one.trans_le hLambdaArg)).symm (pieAnn r):=by
  let E:=sideScaleChart χ (zero_lt_one.trans_le hLambdaArg)
  let U:=E ⁻¹' pieAnn r
  have hU:IsOpen U:=(actual_pieAnn_open r).preimage E.continuous
  have hχ:U⊆{z:ℂ|1/r<Λ*‖χ z‖∧‖χ z‖<r}:=by
    intro z hz
    change 1/r<‖E z‖∧‖E z‖<r at hz
    have hNorm:‖E z‖=«λ»*‖χ z‖:=sideScaleChart_norm χ (zero_lt_one.trans_le hLambdaArg) z
    rw[hNorm] at hz
    exact ⟨hz.1.trans_le (mul_le_mul_of_nonneg_right hLambdaArgΛ (norm_nonneg _)),
      (le_mul_of_one_le_left (norm_nonneg _) hLambdaArg).trans_lt hz.2⟩
  have hE:DifferentiableOn ℂ E U:=by
    have he:⇑E=(fun z:ℂ=>(«λ»:ℂ)*χ z):=rfl
    rw[he]
    exact (hHol.mono hχ).const_mul _
  have hIm:E '' U=pieAnn r:=E.surjective.image_preimage _
  have hD:=DifferentiableOn.invFunOn hE hU E.injective.injOn
  rw[hIm] at hD
  refine hD.congr ?_
  intro z hz
  have hh:E.symm z∈U:=by change E (E.symm z)∈pieAnn r;simpa using hz
  exact (E.injective.injOn.leftInvOn_invFunOn hh).symm.trans (congrArg (invFunOn E U) (E.apply_symm_apply z))

lemma sideChart_inverse_ann {χ:ℂ≃ₜℂ}{r Λ:ℝ}(hΛ:1≤Λ)
    (hHol:DifferentiableOn ℂ χ {z|1/r<Λ*‖χ z‖∧‖χ z‖<r}):
    DifferentiableOn ℂ χ.symm (pieAnn r):=by
  have h:=sideChart_inverse_on_ann («λ»:=1) le_rfl hΛ hHol
  have he:sideScaleChart χ (show 0<(1:ℝ) by norm_num)=χ:=by ext z;change (1:ℂ)*χ z=χ z;simp
  simpa only[he] using h

/-- Actual child families of one parent at the next coarse level. -/
def SideMiddleIndex (p:ℕ→ℕ)(l j i:ℕ):= {k:Fin (p (l*(j+1))) // (k:ℕ)%p (l*j)=i}
def SideLastIndex (p:ℕ→ℕ)(l j i:ℕ):= {k:Fin (p (l*j+1)) // (k:ℕ)%p (l*j)=i}
instance (p:ℕ→ℕ)(l j i:ℕ):Fintype (SideMiddleIndex p l j i):=inferInstanceAs (Fintype {k:Fin (p (l*(j+1))) // (k:ℕ)%p (l*j)=i})
instance (p:ℕ→ℕ)(l j i:ℕ):Fintype (SideLastIndex p l j i):=inferInstanceAs (Fintype {k:Fin (p (l*j+1)) // (k:ℕ)%p (l*j)=i})

def sideMidIndexVal {p:ℕ→ℕ}{l j i:ℕ}(k:SideMiddleIndex p l j i):ℕ:=k.1.val
def sideLastIndexVal {p:ℕ→ℕ}{l j i:ℕ}(k:SideLastIndex p l j i):ℕ:=k.1.val

variable {d:ℕ}{hd:2≤d}{c:ℂ}{p:ℕ→ℕ}{l:ℕ}{r Λ R C δ:ℝ}
    (S:ActualSideMetrics hd c p l r Λ R C δ)

/-- The actual intermediate round atlas: outer scale Λχ,
inner charts literally χ at the next coarse level. -/
def actual_side_middle_round_atlas (hΛ:1≤Λ)(j i:ℕ)(hi:i<p (l*j)):
    RoundAtlas (SideMiddleIndex p l j i) r where
  A:=sideScaleChart (S.χ j i) (zero_lt_one.trans_le hΛ)
  B:=fun k=>S.χ (j+1) (sideMidIndexVal k)
  nest:=by
    intro k z hz
    rw[sideScaleChart_norm]
    have h:=S.nest j (sideMidIndexVal k) k.1.2 z hz
    simpa only[sideMidIndexVal,k.2] using h
  sib:=by
    intro k m hne z hz
    exact S.sib (j+1) (sideMidIndexVal k) k.1.2 (sideMidIndexVal m) m.1.2
      (fun he=>hne (Subtype.ext (Fin.ext he))) z hz
  dA:=sideChart_inverse_on_ann hΛ le_rfl (S.hol j i hi)
  dB:=fun k=>sideChart_inverse_ann hΛ (S.hol (j+1) (sideMidIndexVal k) k.1.2)

theorem actual_side_middle_round_atlas_domain (hΛ:1≤Λ)(j i:ℕ)(hi:i<p (l*j)):
    pieDomain (actual_side_middle_round_atlas S hΛ j i hi).A (actual_side_middle_round_atlas S hΛ j i hi).B r=
      actualSideChartChildPiece p l S.χ r Λ j i:=by
  ext z
  change (‖sideScaleChart (S.χ j i) (zero_lt_one.trans_le hΛ) z‖<r∧
    ∀k:SideMiddleIndex p l j i,1/r<‖S.χ (j+1) (sideMidIndexVal k) z‖)↔_
  rw[sideScaleChart_norm]
  constructor
  · intro hz;exact ⟨hz.1,fun k hk he=>hz.2 ⟨⟨k,hk⟩,he⟩⟩
  · intro hz;exact ⟨hz.1,fun k=>hz.2 _ k.1.2 k.2⟩

/-- Last atlas uses the true Euclidean mark holes with radius ρ. -/
def actual_side_last_round_atlas (hΛ:1≤Λ)(j i:ℕ)(hi:i<p (l*j)):
    RoundAtlas (SideLastIndex p l j i) r where
  A:=sideScaleChart (S.χ j i) (zero_lt_one.trans_le hΛ)
  B:=fun k=>sideNormalizer (actualSideMark d c (sideLastIndexVal k)) (S.ρ j (sideLastIndexVal k)) (S.ρ_pos j _ k.1.2)
  nest:=by
    intro k z hz
    rw[sideScaleChart_norm]
    have hp:=S.ρ_pos j (sideLastIndexVal k) k.1.2
    have hn:‖z-actualSideMark d c (sideLastIndexVal k)‖<r*S.ρ j (sideLastIndexVal k):=by
      rw[side_normalizer_formula,norm_mul,norm_inv,norm_real,Real.norm_of_nonneg hp.le, inv_mul_eq_div,div_lt_iff₀ hp] at hz
      exact hz
    have h:=S.ρ_nest j _ k.1.2 z hn
    simpa only[sideLastIndexVal,k.2] using h
  sib:=by
    intro k m hne z hz
    have hp:=S.ρ_pos j (sideLastIndexVal k) k.1.2
    have hq:=S.ρ_pos j (sideLastIndexVal m) m.1.2
    rw[side_normalizer_formula,norm_mul,norm_inv,norm_real,Real.norm_of_nonneg hp.le,inv_mul_eq_div,div_lt_iff₀ hp] at hz
    rw[side_normalizer_formula,norm_mul,norm_inv,norm_real,Real.norm_of_nonneg hq.le,inv_mul_eq_div,le_div_iff₀ hq]
    exact S.ρ_sib j _ k.1.2 _ m.1.2 (fun he=>hne (Subtype.ext (Fin.ext he))) z hz
  dA:=sideChart_inverse_on_ann hΛ le_rfl (S.hol j i hi)
  dB:=fun k=>(actual_side_normalizer_affine (actualSideMark d c (sideLastIndexVal k)) (S.ρ_pos j _ k.1.2)).invhol.differentiableOn

theorem actual_side_last_round_atlas_domain (hΛ:1≤Λ)(j i:ℕ)(hi:i<p (l*j)):
    pieDomain (actual_side_last_round_atlas S hΛ j i hi).A (actual_side_last_round_atlas S hΛ j i hi).B r=
      actualSideChartLastPiece d c p l S.χ S.ρ r Λ j i:=by
  ext z
  change (‖sideScaleChart (S.χ j i) (zero_lt_one.trans_le hΛ) z‖<r∧
    ∀k:SideLastIndex p l j i,1/r<‖sideNormalizer (actualSideMark d c (sideLastIndexVal k))
      (S.ρ j (sideLastIndexVal k)) (S.ρ_pos j _ k.1.2) z‖)↔_
  rw[sideScaleChart_norm]
  have h(i':SideLastIndex p l j i):
    1/r<‖sideNormalizer (actualSideMark d c (sideLastIndexVal i')) (S.ρ j (sideLastIndexVal i')) (S.ρ_pos j _ i'.1.2) z‖↔
      S.ρ j (sideLastIndexVal i')/r<‖z-actualSideMark d c (sideLastIndexVal i')‖:=by
    have hp:=S.ρ_pos j (sideLastIndexVal i') i'.1.2
    rw[side_normalizer_formula,norm_mul,norm_inv,norm_real,Real.norm_of_nonneg hp.le,inv_mul_eq_div,lt_div_iff₀ hp]
    rw[div_mul_eq_mul_div,one_mul]
  simp only[h]
  constructor
  · intro hz;exact ⟨hz.1,fun k hk he=>hz.2 ⟨⟨k,hk⟩,he⟩⟩
  · intro hz;exact ⟨hz.1,fun k=>hz.2 _ k.1.2 k.2⟩

end GeneralMultibrot.ActualB14PieceQc
