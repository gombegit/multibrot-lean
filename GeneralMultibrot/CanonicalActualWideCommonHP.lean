/-
Private general-degree Multibrot AL5.2/6.2. Transport genuine
marked wide rectangles between DIFFERENT ordinary universal
end charts of the same actual punctured surface. Every marked
real access in either chart is finite; determinant and the
actual boundary equation exclude a pole on that access.
Thus all actual intrinsic >5 classes can be realized in ONE
common upper-half-plane coordinate with their width unchanged.
-/
module
public import GeneralMultibrot.CanonicalWideSimultaneous
public import GeneralMultibrot.CanonicalOrdinarySideClass

@[expose] public section
open Set Filter Topology Complex Function
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
noncomputable section
namespace GeneralMultibrot.CanonicalActualWideCommonHP
set_option maxHeartbeats 2400000

/-- Exact Möbius boundary equation between DIFFERENT true
end charts of the same actual surface. The denominator is
nonzero at every ordinary real marked access, as both the
source and the target true boundary marks are finite. -/
theorem actual_hp_end_cross_mark_eq {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){e base target:ι}
    {U U' T T':ℂ→ℂ}(L:Lift (P e) (P base) (h e) (h base) U U')
    (D:Lift (P base) (P target) (h base) (h target) T T')
    {a b c d:ℝ}(M:Mob (h base) (h target) T a b c d)(x:ℝ):
    c*hpEndMark H L x+d≠0∧hpEndMark H (L.trans D) x=
      (a*hpEndMark H L x+b)/(c*hpEndMark H L x+d):=by
  let p:=hpEndMark H L x
  let q:=hpEndMark H (L.trans D) x
  let f:ℂ→ℂ:=se (h base)∘U
  let g:ℂ→ℂ:=se (h target)∘T∘U
  let V:=𝓝[S (h e)] (x:ℂ)
  have hf:Tendsto f V (𝓝 (p:ℂ)):=(hpEndOrdinaryPoint H L x).lim
  have hg:Tendsto g V (𝓝 (q:ℂ)):=(hpEndOrdinaryPoint H (L.trans D) x).lim
  have hEq:(fun z=>g z*(c*f z+d))=ᶠ[V](fun z=>a*f z+b):=by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact M.eq _ (L.m hz)
  letI:V.NeBot:=real_neBot (h e) (H.pos _) x
  have hE:=tendsto_nhds_unique ((hg.mul ((hf.const_mul (c:ℂ)).add_const (d:ℂ))).congr' hEq)
    ((hf.const_mul (a:ℂ)).add_const (b:ℂ))
  have hE':q*(c*p+d)=a*p+b:=by simpa using congrArg Complex.re hE
  have hN:c*p+d≠0:=by
    intro h
    have h':a*p+b=0:=by rw [h,mul_zero] at hE';exact hE'.symm
    have hdet:a*d-b*c=0:=by
      calc
        a*d-b*c=a*(c*p+d)-c*(a*p+b):=by ring
        _=0:=by rw [h,h'];ring
    rw [M.det] at hdet
    norm_num at hdet
  exact ⟨hN,(eq_div_iff hN).mpr hE'⟩

/-- Same actual lifted ordinary side, in the chosen new common
end chart. This changes a chart, never a ray label or deck turn. -/
def rebase {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}{H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base target:ι}
    (A:LiftedHPSide H S₀ base){T R:ℂ→ℂ}
    (L:Lift (P base) (P target) (h base) (h target) T R):LiftedHPSide H S₀ target:=
  ⟨A.e,A.side,A.turn,T∘A.T,A.T'∘R,A.L.trans L⟩

/-- Width of the actual marked HP rectangle is unchanged under
a genuine common-base lift comparison, including different
source/target end charts. -/
theorem actual_rebase_marked_HP_rectangle {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){S₀:MarkedSidePartition ι}{base target:ι}
    (A B:LiftedHPSide H S₀ base){T T':ℂ→ℂ}
    (L:Lift (P base) (P target) (h base) (h target) T T')
    {W:ℝ}{F G:ℂ→ℂ}(R:MarkedHPRectangle W A.ideal B.ideal F G):
    ∃F' G',MarkedHPRectangle W (rebase A L).ideal (rebase B L).ideal F' G':=by
  obtain ⟨a,b,c,d,M⟩:=exists_mob (H.pos base) (H.pos target) L
  let M₀:=realMobius a b c d
  let V:=se (h base)∘T'∘sl (h target)
  have hdet:0<a*d-b*c:=by rw [M.det];norm_num
  have hcd:c≠0∨d≠0:=by
    by_contra! e
    obtain ⟨hc,hd⟩:=e
    have he:=M.det
    simp [hc,hd] at he
  have Mmap:=realMobius_maps hdet
  have Md:DifferentiableOn ℂ M₀ upperHP:=fun z hz=>by
    have hn:=realMobius_den hcd hz
    have hd:DifferentiableAt ℂ M₀ z:=by
      change DifferentiableAt ℂ (fun w:ℂ=>((a:ℂ)*w+b)/((c:ℂ)*w+d)) z
      fun_prop (disch:=assumption)
    exact hd.differentiableWithinAt
  have Vmap:MapsTo V upperHP upperHP:=(se_maps (H.pos base)).comp (L.m'.comp (sl_maps (H.pos target)))
  have Vd:DifferentiableOn ℂ V upperHP:=(se_diff _).differentiableOn.comp
    (L.d'.comp (sl_diff _) (sl_maps (H.pos target))) (L.m'.comp (sl_maps (H.pos target)))
  have hM:∀z∈upperHP,M₀ z=se (h target) (T (sl (h base) z)):=by
    intro z hz
    have e:=M.eq _ (sl_maps (H.pos base) hz)
    change se (h target) (T (sl (h base) z))*((c:ℂ)*se (h base) (sl (h base) z)+d)=
      (a:ℂ)*se (h base) (sl (h base) z)+b at e
    rw [se_sl (H.pos base) hz] at e
    exact (div_eq_iff (realMobius_den hcd hz)).mpr e.symm
  have hL:∀z∈upperHP,V (M₀ z)=z:=by
    intro z hz
    dsimp [V]
    rw [hM z hz,sl_se (H.pos target) (L.m (sl_maps (H.pos base) hz)),L.l _ (sl_maps (H.pos base) hz),se_sl (H.pos base) hz]
  have hR:∀z∈upperHP,M₀ (V z)=z:=by
    intro z hz
    rw [hM _ (Vmap hz)]
    dsimp [V]
    rw [sl_se (H.pos base) (L.m' (sl_maps (H.pos target) hz)),L.r _ (sl_maps (H.pos target) hz),se_sl (H.pos target) hz]
  let F':=M₀∘F
  let G':=G∘V
  have transfer {C:LiftedHPSide H S₀ base}{x:ℝ}(hx:x∈C.ideal):
      ∃y∈(rebase C L).ideal,Tendsto M₀ (𝓝 (x:ℂ)) (𝓝 (y:ℂ)):=by
    obtain ⟨s,hs,rfl⟩:=hx
    have hn:=actual_hp_end_cross_mark_eq H C.L L M s
    let y:=hpEndMark H (C.L.trans L) s
    have hnc:(c:ℂ)*hpEndMark H C.L s+d≠0:=by exact_mod_cast hn.1
    have hd:ContinuousAt M₀ (hpEndMark H C.L s:ℂ):=by
      unfold M₀ realMobius
      fun_prop (disch:=assumption)
    have he:M₀ (hpEndMark H C.L s:ℂ)=(y:ℂ):=by
      change realMobius a b c d (hpEndMark H C.L s:ℂ)=((hpEndMark H (C.L.trans L) s:ℝ):ℂ)
      unfold realMobius
      exact_mod_cast hn.2.symm
    have hlim:=hd.tendsto
    rw [he] at hlim
    exact ⟨y,⟨s,hs,rfl⟩,hlim⟩
  refine ⟨F',G',⟨R.pos,Md.comp R.d R.m,R.d'.comp Vd Vmap,Mmap.comp R.m,R.m'.comp Vmap,?_,?_,?_,?_⟩⟩
  · intro z hz;dsimp [F',G'];rw [hL _ (R.m hz),R.l z hz]
  · intro z hz;dsimp [F',G'];rw [R.r _ (Vmap hz),hR z hz]
  · intro s hs
    obtain ⟨x,hx,hlim⟩:=R.start s hs
    obtain ⟨y,hy,hL⟩:=transfer hx
    exact ⟨y,hy,hL.comp hlim⟩
  · intro s hs
    obtain ⟨x,hx,hlim⟩:=R.fin s hs
    obtain ⟨y,hy,hL⟩:=transfer hx
    exact ⟨y,hy,hL.comp hlim⟩

/-- Rebase an entire genuinely wide marked side class to any
one common true ordinary end chart. If the finite real order
of the two chosen sides reverses, reverse the actual rectangle.
The resulting marked sides are exactly the rebased original
sides, not an independently picked replacement class.
-/
theorem actual_rebase_wide_class {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}{H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base target:ι}
    (R:WideMarkedSideClass H S₀ base){T T':ℂ→ℂ}
    (L:Lift (P base) (P target) (h base) (h target) T T'):
    ∃W:WideMarkedSideClass H S₀ target,W.W=R.W∧
      ((W.left=rebase R.left L∧W.right=rebase R.right L)∨
        (W.left=rebase R.right L∧W.right=rebase R.left L)):=by
  obtain ⟨a,b,c,d,M⟩:=exists_mob (H.pos base) (H.pos target) L
  let A:=rebase R.left L
  let B:=rebase R.right L
  have hA:=actual_hp_end_cross_mark_eq H R.left.L L M R.left.mid
  have hB:=actual_hp_end_cross_mark_eq H R.right.L L M R.right.mid
  have hNe:A.chosen≠B.chosen:=by
    intro he
    change hpEndMark H (R.left.L.trans L) R.left.mid=hpEndMark H (R.right.L.trans L) R.right.mid at he
    rw [hA.2,hB.2] at he
    have hE: (a*R.left.chosen+b)*(c*R.right.chosen+d)=
      (a*R.right.chosen+b)*(c*R.left.chosen+d):=(div_eq_div_iff hA.1 hB.1).mp he
    have hZ:(a*d-b*c)*(R.left.chosen-R.right.chosen)=0:=by linear_combination hE
    rw [M.det,one_mul] at hZ
    exact R.ord.ne (sub_eq_zero.mp hZ)
  obtain ⟨F,G,Q⟩:=actual_rebase_marked_HP_rectangle H R.left R.right L R.rectangle
  rcases lt_or_gt_of_ne hNe with h|h
  · exact ⟨⟨A,B,h,R.W,R.wide,F,G,Q⟩,rfl,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨B,A,h,R.W,R.wide,F∘rt R.W,rt R.W∘G,Q.reverse⟩,rfl,Or.inr ⟨rfl,rfl⟩⟩

end GeneralMultibrot.CanonicalActualWideCommonHP
