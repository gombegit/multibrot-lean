/-
Private general-degree Multibrot AL6.2. Exact change of the
common universal-strip chart for genuine wide marked side
rectangles. Intrinsic rectangles based at DIFFERENT physical
inner ends are brought into ONE genuine universal cover,
retaining actual ordinary intervals and unchanged width.
No duplicate pair or false positive deck distinction arises
from selecting different base strips.
-/
module
public import GeneralMultibrot.CanonicalWideSimultaneous

@[expose] public section
open Set Filter Topology Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)
open FoliatedRectangleFlow (Bx)
set_option maxHeartbeats 2000000

def LiftedHPSide.rebase {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base base':ι}
    (A:LiftedHPSide H S₀ base){T T':ℂ→ℂ}(D:Lift (P base) (P base') (h base) (h base') T T'):
    LiftedHPSide H S₀ base':=
  ⟨A.e,A.side,A.turn,T∘A.T,A.T'∘T',A.L.trans D⟩

/-- A change of physical universal base cannot send an ordinary
finite marked endpoint to infinity: both genuine ordinary
limits exist; the actual determinant-one identity then proves
the denominator nonzero. -/
theorem hpEndMark_rebase_eq {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){e base base':ι}{U U' T T':ℂ→ℂ}
    (L:Lift (P e) (P base) (h e) (h base) U U')
    (D:Lift (P base) (P base') (h base) (h base') T T')
    {a b c d:ℝ}(M:Mob (h base) (h base') T a b c d)(x:ℝ):
    c*hpEndMark H L x+d≠0∧hpEndMark H (L.trans D) x=
      (a*hpEndMark H L x+b)/(c*hpEndMark H L x+d):=by
  let p:=hpEndMark H L x
  let q:=hpEndMark H (L.trans D) x
  let f:ℂ→ℂ:=se (h base)∘U
  let g:ℂ→ℂ:=se (h base')∘T∘U
  let H₀:=𝓝[S (h e)] (x:ℂ)
  have hf:Tendsto f H₀ (𝓝 (p:ℂ)):=(hpEndOrdinaryPoint H L x).lim
  have hg:Tendsto g H₀ (𝓝 (q:ℂ)):=(hpEndOrdinaryPoint H (L.trans D) x).lim
  have h1:=hg.mul ((hf.const_mul (c:ℂ)).add_const (d:ℂ))
  have h2:=(hf.const_mul (a:ℂ)).add_const (b:ℂ)
  have hEq:(fun z=>g z*(c*f z+d))=ᶠ[H₀](fun z=>a*f z+b):=by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact M.eq _ (L.m hz)
  letI:=real_neBot (h e) (H.pos _) x
  have he:=tendsto_nhds_unique (h1.congr' hEq) h2
  have hR:q*(c*p+d)=a*p+b:=by simpa using congrArg Complex.re he
  have hn:c*p+d≠0:=by
    intro hz
    have ha:a*p+b=0:=by rw [hz,mul_zero] at hR;exact hR.symm
    have hzero:a*d-b*c=0:=by linear_combination a*hz-c*ha
    linarith [M.det]
  exact ⟨hn,(eq_div_iff hn).mpr hR⟩

theorem actual_rebase_marked_rectangle {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h)
    {S₀ : MarkedSidePartition ι} {base base' : ι} (A B : LiftedHPSide H S₀ base)
    {W : ℝ} {F G : ℂ→ℂ} (R : MarkedHPRectangle W A.ideal B.ideal F G)
    {T T' : ℂ→ℂ} (Dk : Lift (P base) (P base') (h base) (h base') T T')
    {a b c d : ℝ} (M : Mob (h base) (h base') T a b c d) :
    ∃ F' G',MarkedHPRectangle W (A.rebase Dk).ideal (B.rebase Dk).ideal F' G' := by
  let M₀ := realMobius a b c d
  let V := se (h base)∘T'∘sl (h base')
  have hh := H.pos base'
  have h₀:=H.pos base
  have hdet : 0<a*d-b*c := by rw [M.det];norm_num
  have hcd : c≠0∨d≠0 := by
    by_contra! e
    obtain ⟨hc,hd⟩ := e
    have he := M.det
    simp [hc,hd] at he
  have Mmap := realMobius_maps hdet
  have Md : DifferentiableOn ℂ M₀ upperHP := fun z hz=>by
    have hn := realMobius_den hcd hz
    have hd : DifferentiableAt ℂ M₀ z := by
      change DifferentiableAt ℂ (fun w : ℂ=>((a:ℂ)*w+b)/((c:ℂ)*w+d)) z
      fun_prop (disch:=assumption)
    exact hd.differentiableWithinAt
  have Vmap : MapsTo V upperHP upperHP := (se_maps h₀).comp (Dk.m'.comp (sl_maps hh))
  have Vd : DifferentiableOn ℂ V upperHP := (se_diff _).differentiableOn.comp
    (Dk.d'.comp (sl_diff _) (sl_maps hh)) (Dk.m'.comp (sl_maps hh))
  have hM : ∀ z∈upperHP,M₀ z=se (h base') (T (sl (h base) z)) := by
    intro z hz
    have e := M.eq _ (sl_maps h₀ hz)
    change se (h base') (T (sl (h base) z))*((c:ℂ)*se (h base) (sl (h base) z)+d)=
      (a:ℂ)*se (h base) (sl (h base) z)+b at e
    rw [se_sl h₀ hz] at e
    exact (div_eq_iff (realMobius_den hcd hz)).mpr e.symm
  have hL : ∀ z∈upperHP,V (M₀ z)=z := by
    intro z hz
    dsimp [V]
    rw [hM z hz,sl_se hh (Dk.m (sl_maps h₀ hz)),Dk.l _ (sl_maps h₀ hz),se_sl h₀ hz]
  have hR : ∀ z∈upperHP,M₀ (V z)=z := by
    intro z hz
    rw [hM _ (Vmap hz)]
    dsimp [V]
    rw [sl_se h₀ (Dk.m' (sl_maps hh hz)),Dk.r _ (sl_maps hh hz),se_sl hh hz]
  let F' := M₀∘F
  let G' := G∘V
  have transfer {S : LiftedHPSide H S₀ base} {k : ℝ} (hk : k∈S.ideal) :
      ∃ k'∈(S.rebase Dk).ideal,Tendsto M₀ (𝓝 (k:ℂ)) (𝓝 (k':ℂ)) := by
    obtain ⟨x,hx,rfl⟩ := hk
    have hn := hpEndMark_rebase_eq H S.L Dk M x
    let k' := hpEndMark H (S.L.trans Dk) x
    have hnc : (c:ℂ)*hpEndMark H S.L x+d≠0 := by exact_mod_cast hn.1
    have hc : ContinuousAt M₀ (hpEndMark H S.L x:ℂ) := by
      unfold M₀ realMobius
      fun_prop (disch:=assumption)
    have eq : M₀ (hpEndMark H S.L x:ℂ)=(k':ℂ) := by
      change realMobius a b c d (hpEndMark H S.L x:ℂ)=((hpEndMark H (S.L.trans Dk) x:ℝ):ℂ)
      unfold realMobius
      exact_mod_cast hn.2.symm
    have he := hc.tendsto
    rw [eq] at he
    exact ⟨k',⟨x,hx,rfl⟩,he⟩
  refine ⟨F',G',⟨R.pos,Md.comp R.d R.m,R.d'.comp Vd Vmap,Mmap.comp R.m,R.m'.comp Vmap,?_,?_,?_,?_⟩⟩
  · intro z hz;dsimp [F',G'];rw [hL _ (R.m hz),R.l z hz]
  · intro z hz;dsimp [F',G'];rw [R.r _ (Vmap hz),hR z hz]
  · intro s hs
    obtain ⟨k,hk,hlim⟩ := R.start s hs
    obtain ⟨k',hk',hm⟩ := transfer hk
    exact ⟨k',hk',hm.comp hlim⟩
  · intro s hs
    obtain ⟨k,hk,hlim⟩ := R.fin s hs
    obtain ⟨k',hk',hm⟩ := transfer hk
    exact ⟨k',hk',hm.comp hlim⟩

/-- Rebase every actual wide class to any one chosen common
genuine universal strip. Order reversal at infinity is handled
by the true reversed rectangle and exact swapped side labels. -/
theorem actual_wide_class_rebase {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){S₀:MarkedSidePartition ι}{base base':ι}(R:WideMarkedSideClass H S₀ base)
    {T T':ℂ→ℂ}(D:Lift (P base) (P base') (h base) (h base') T T'):
    ∃R':WideMarkedSideClass H S₀ base',R'.W=R.W∧
      ((R'.left=R.left.rebase D∧R'.right=R.right.rebase D)∨
       (R'.left=R.right.rebase D∧R'.right=R.left.rebase D)):=by
  obtain ⟨a,b,c,d,M⟩:=exists_mob (H.pos base) (H.pos base') D
  obtain ⟨F,G,rect⟩:=actual_rebase_marked_rectangle H R.left R.right R.rectangle D M
  let L:=R.left.rebase D
  let U:=R.right.rebase D
  have hL:=hpEndMark_rebase_eq H R.left.L D M R.left.mid
  have hU:=hpEndMark_rebase_eq H R.right.L D M R.right.mid
  change c*R.left.chosen+d≠0∧L.chosen=(a*R.left.chosen+b)/(c*R.left.chosen+d) at hL
  change c*R.right.chosen+d≠0∧U.chosen=(a*R.right.chosen+b)/(c*R.right.chosen+d) at hU
  have hne:L.chosen≠U.chosen:=by
    intro he
    rw [hL.2,hU.2,div_eq_div_iff hL.1 hU.1] at he
    have hEq:(a*d-b*c)*(R.left.chosen-R.right.chosen)=0:=by linear_combination he
    rw [M.det,one_mul] at hEq
    exact R.ord.ne (sub_eq_zero.mp hEq)
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨⟨L,U,h,R.W,R.wide,F,G,rect⟩,rfl,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨U,L,h,R.W,R.wide,F∘rt R.W,rt R.W∘G,rect.reverse⟩,rfl,Or.inr ⟨rfl,rfl⟩⟩

/-- Existence of a true base-change isomorphism of any two
actual universal covers of the same physical domain. -/
theorem actual_wide_class_common_base {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){S₀:MarkedSidePartition ι}{base:ι}(R:WideMarkedSideClass H S₀ base)(base':ι):
    ∃T T',∃D:Lift (P base) (P base') (h base) (h base') T T',
      ∃R':WideMarkedSideClass H S₀ base',R'.W=R.W∧
      ((R'.left=R.left.rebase D∧R'.right=R.right.rebase D)∨
       (R'.left=R.right.rebase D∧R'.right=R.left.rebase D)):=by
  let z:ℂ:=(h base/2:ℝ)*I
  have hz:z∈S (h base):=by
    change 0<z.im∧z.im<h base
    rw [show z.im=h base/2 by simp [z]]
    exact ⟨half_pos (H.pos base),half_lt_self (H.pos base)⟩
  obtain ⟨w,hw,he⟩:=(H.af base').surj _ ((H.af base).maps hz)
  obtain ⟨T,T',D,_⟩:=(H.af base).exists_lift (H.af base') hz hw he.symm
  exact ⟨T,T',D,actual_wide_class_rebase H R D⟩

end GeneralMultibrot.CanonicalIdeal
