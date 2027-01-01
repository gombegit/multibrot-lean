/-
Finite ordinary side marks under a true reflected polynomial
cover. This is the actual inverse-obstacle version of the free
side lemma: distinct petal continua are allowed. The count uses
the actual local peripheral degree, not an absolute phase index.
-/
module
public import GeneralMultibrot.ActualDLFreeSidePullback
public import GeneralMultibrot.CanonicalActualPairedMarksNoCross
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDLFilteredOrdinaryAccess GeneralMultibrot.ActualDLFreeSidePullback
open GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip (shifted_fundamental)
namespace GeneralMultibrot.ActualDLInverseFiniteSideMarks
set_option maxHeartbeats 1400000

/-- A true compact inverse obstacle cannot approach a free
ordinary phase whose genuine forward image avoids the entire
target obstacle, even when the two compact holes are different. -/
theorem actual_inverse_obstacle_free_side {K L X Y T U:Set ℂ}
    {φ θ φ' θ' P Q F M:ℂ→ℂ}{h k:ℝ}
    (E:ExteriorPair K φ θ)(E':ExteriorPair L φ' θ')
    (hU:IsCompact U)(hX:IsOpen X)(hKX:K⊆X)
    (A:AF (X\K) (𝓝ˢ K) P h)(RA:ReflectedOrdinaryEnd θ P h)
    (RB:ReflectedOrdinaryEnd θ' Q k)
    (hM:MapsTo M (S h) (S k))(hComm:∀z∈S h,Q (M z)=F (P z))
    {b:ℝ→ℝ}(hLim:∀x:ℝ,Tendsto M (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ)))
    (hMap:∀z∈U\K,z∈X\K→F z∈T\L)
    {x:ℝ}(hFree:RB.axisPhase (b x)∉closure (θ' '' (T\L))):
    RA.axisPhase x∉closure (θ ''(U\K)):=by
  classical
  intro h
  obtain ⟨v,hv,hl⟩:=mem_closure_iff_seq_limit.1 h
  choose z hz he using hv
  have hLimS:Tendsto (θ∘z) atTop (𝓝 (RA.axisPhase x)):=hl.congr' (Eventually.of_forall fun n=>(he n).symm)
  have hzU:∀ᶠ n in atTop,z n∈U\K:=Eventually.of_forall hz
  have hzX:=actual_compact_obstacle_approach_mem E hU hX hKX (RA.axisPhase_norm x) hzU hLimS
  have hTlim:=actual_filtered_mark_return (Y':=Y) E E' (show X\K⊆Kᶜ from fun _ hz=>hz.2) A RA RB hM hComm hLim x hzX hLimS
  have hT:∀ᶠ n in atTop,(θ'∘F∘z) n∈closure (θ' ''(T\L)):=by
    filter_upwards [hzU,hzX] with n h1 h2
    exact subset_closure (mem_image_of_mem _ (hMap _ h1 h2))
  exact hFree (isClosed_closure.mem_of_tendsto hTlim hT)

/-- A genuine monotone real degree lift has its one-turn integer
translation identity at every integer deck. -/
theorem actual_lift_integer_degree {e:ℕ}{b:ℝ→ℝ}(hp:∀x,b (x+1)=b x+(e:ℝ)):
    ∀x:ℝ,∀n:ℤ,b (x+n)=b x+(n:ℝ)*(e:ℝ):=by
  intro x n
  induction n using Int.induction_on with
  | zero=>simp
  | succ n ih=>
    have h:=hp (x+n)
    push_cast at ih h ⊢
    rw[show x+((n:ℝ)+1)=x+(n:ℝ)+1 by ring,h,ih]
    ring
  | pred n ih=>
    have h:=hp (x+(-n-1:ℤ))
    push_cast at ih h ⊢
    rw[show x+(-(n:ℝ)-1)+1=x+(-(n:ℝ)) by ring,ih] at h
    linarith


/-- The complete preimage of finitely many circular target marks
under a true increasing degree-e real lift has at most e times
as many circular source marks. The finite set is explicitly
constructed from a single source turn and the genuine axis maps. -/
theorem actual_finite_inverse_axis_marks {θ θ' P Q:ℂ→ℂ}{h k:ℝ}
    (RA:ReflectedOrdinaryEnd θ P h)(RB:ReflectedOrdinaryEnd θ' Q k)
    {e:ℕ}(he:0<e){b:ℝ→ℝ}(hb:StrictMono b)(hp:∀x,b (x+1)=b x+(e:ℝ))
    {C:Set ℂ}(hC:C.Finite)(hCn:C.Nonempty)(hCN:∀q∈C,‖q‖=1):
    ∃C':Set ℂ,C'.Finite∧C'.Nonempty∧(∀q∈C',‖q‖=1)∧C'.ncard≤C.ncard*e∧
      ∀x:ℝ,RB.axisPhase (b x)∈C→RA.axisPhase x∈C':=by
  classical
  letI:Finite C:=hC
  have hChoice(q:C):∃y:ℝ,y∈Ico (b 0) (b 0+1)∧RB.axisPhase y=q:=by
    obtain ⟨z,hz⟩:=RB.axisPhase_onto_sphere (hCN _ q.2)
    obtain ⟨n,hn,hn'⟩:=shifted_fundamental (b 0) z
    let y:=z-(n:ℝ)
    refine ⟨y,⟨by dsimp[y];linarith,by dsimp[y];push_cast at hn';linarith⟩,?_⟩
    have he:=RB.axisPhase_period y n
    rw[show y+(n:ℝ)=z by dsimp[y];ring,hz] at he
    exact he.symm
  choose y hy hyP using hChoice
  let v:C×Fin e→ℂ:=fun i=>RA.axisPhase (invFun b (y i.1+i.2.val))
  let C':Set ℂ:=range v
  have hFinite:C'.Finite:=finite_range v
  obtain ⟨q,hq⟩:=hCn
  have hN:C'.Nonempty:=⟨v (⟨q,hq⟩,⟨0,he⟩),mem_range_self _⟩
  have hCard:C'.ncard≤C.ncard*e:=by
    have hh:=Set.ncard_image_le (f:=v) (s:=univ) (finite_univ (α:=C×Fin e))
    rw[image_univ] at hh
    rw[←Set.ncard_coe C,ncard_univ]
    simpa only[ncard_univ,Nat.card_prod,Nat.card_fin,C'] using hh
  refine ⟨C',hFinite,hN,?_,hCard,?_⟩
  · rintro _ ⟨i,rfl⟩;exact RA.axisPhase_norm _
  intro x hx
  obtain ⟨n,hn,hn'⟩:=shifted_fundamental (0:ℝ) x
  let w:=x-(n:ℝ)
  have hw:w∈Ico (0:ℝ) 1:=⟨by dsimp[w];linarith,by dsimp[w];push_cast at hn';linarith⟩
  have hX:x=w+(n:ℝ):=by dsimp[w];ring
  have hBX:b x=b w+(n:ℝ)*(e:ℝ):=by rw[hX,actual_lift_integer_degree hp]
  have hBPhase:RB.axisPhase (b x)=RB.axisPhase (b w):=by
    rw[hBX,show (n:ℝ)*(e:ℝ)=((n*(e:ℤ):ℤ):ℝ) by push_cast;rfl,RB.axisPhase_period]
  let q:C:=⟨RB.axisPhase (b w),hBPhase ▸ hx⟩
  obtain ⟨j,hj⟩:=RB.axisPhase_fibers.1 (show RB.axisPhase (y q)=RB.axisPhase (b w) from hyP q)
  have hwB:b w∈Ico (b 0) (b 0+e):=⟨hb.monotone hw.1,by
    have h:=hb hw.2
    have he:b 1=b 0+e:=by simpa only[zero_add] using hp 0
    rwa[he] at h⟩
  have hj0:0≤j:=by
    have hh:(-1:ℝ)<(j:ℝ):=by linarith[(hy q).2,hwB.1,hj]
    have hh':(-1:ℤ)<j:=by exact_mod_cast hh
    omega
  have hjE:j<(e:ℤ):=by
    exact_mod_cast (show (j:ℝ)<(e:ℝ) by linarith[(hy q).1,hwB.2,hj])
  let i:Fin e:=⟨j.toNat,by omega⟩
  have hji:(i.val:ℝ)=(j:ℝ):=by exact_mod_cast Int.toNat_of_nonneg hj0
  have hEq:y q+(i.val:ℝ)=b w:=by rw[hji,←hj]
  have hInv:invFun b (y q+(i.val:ℝ))=w:=by rw[hEq];exact leftInverse_invFun hb.injective w
  refine ⟨(q,i),?_⟩
  change RA.axisPhase (invFun b (y q+(i.val:ℝ)))=RA.axisPhase x
  rw[hInv,hX,RA.axisPhase_period]

/-- Finite actual marks of every compact inverse obstacle, walked
through the honest reflected cover and its local complete
invariance. There are no extra unaccounted circular limit marks. -/
theorem actual_inverse_obstacle_finite_marks {K L X Y T U:Set ℂ}
    {φ θ φ' θ' P Q F M:ℂ→ℂ}{h k:ℝ}
    (E:ExteriorPair K φ θ)(E':ExteriorPair L φ' θ')
    (hU:IsCompact U)(hX:IsOpen X)(hKX:K⊆X)
    (A:AF (X\K) (𝓝ˢ K) P h)(RA:ReflectedOrdinaryEnd θ P h)
    (RB:ReflectedOrdinaryEnd θ' Q k)
    (hM:MapsTo M (S h) (S k))(hComm:∀z∈S h,Q (M z)=F (P z))
    {e:ℕ}(he:0<e){b:ℝ→ℝ}(hb:StrictMono b)(hp:∀x,b (x+1)=b x+(e:ℝ))
    (hLim:∀x:ℝ,Tendsto M (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ)))
    (hMap:∀z∈U\K,z∈X\K→F z∈T\L)
    {C:Set ℂ}(hC:C.Finite)(hCn:C.Nonempty)(hCN:∀q∈C,‖q‖=1)
    (hCover:∀q∈closure (θ' ''(T\L)),‖q‖=1→q∈C):
    ∃C':Set ℂ,C'.Finite∧C'.Nonempty∧(∀q∈C',‖q‖=1)∧C'.ncard≤C.ncard*e∧
      ∀q∈closure (θ ''(U\K)),‖q‖=1→q∈C':=by
  obtain ⟨C',hF,hN,hNorm,hCard,hAll⟩:=actual_finite_inverse_axis_marks RA RB he hb hp hC hCn hCN
  refine ⟨C',hF,hN,hNorm,hCard,?_⟩
  intro q hq hNq
  obtain ⟨x,hx⟩:=RA.axisPhase_onto_sphere hNq
  have hForward:RB.axisPhase (b x)∈closure (θ' ''(T\L)):=by
    by_contra he'
    exact actual_inverse_obstacle_free_side (Y:=Y) E E' hU hX hKX A RA RB hM hComm hLim hMap he' (hx.symm ▸ hq)
  exact hx ▸ hAll x (hCover _ hForward (RB.axisPhase_norm _))

/-- Sort a finite actual covering set of unit ordinary marks into
a literal one-period list. This works for a provably finite
superset of the obstacle's circular contacts as well. -/
theorem actual_sort_axis_mark_cover {θ P:ℂ→ℂ}{h:ℝ}
    (R:ReflectedOrdinaryEnd θ P h){C:Set ℂ}(hC:C.Finite)(hCn:C.Nonempty)
    (hCN:∀q∈C,‖q‖=1):
    ∃m:ℕ,m=C.ncard∧0<m∧∃r:ℕ→ℝ,(∀i<m,r i<r (i+1))∧r m=r 0+1∧
      (∀x:ℝ,R.axisPhase x∈C↔∃i:Fin m,∃n:ℤ,x=r i+n):=by
  classical
  letI:Finite C:=hC
  letI:Nonempty C:=hCn.coe_sort
  let m:=Nat.card C
  have hm:0<m:=Nat.card_pos
  let e:Fin m≃C:=(Nat.equivFinOfCardPos hm.ne').symm
  have hChoose(i:Fin m):∃v:ℝ,v∈Ico (0:ℝ) 1∧R.axisPhase v=(e i:ℂ):=by
    obtain ⟨z,hz⟩:=R.axisPhase_onto_sphere (hCN _ (e i).2)
    obtain ⟨n,hn,hn'⟩:=shifted_fundamental 0 z
    let v:=z-(n:ℝ)
    have hv:v∈Ico (0:ℝ) 1:=⟨by dsimp[v];linarith,by dsimp[v];push_cast at hn';linarith⟩
    have he:=R.axisPhase_period v n
    rw[show v+(n:ℝ)=z by dsimp[v];ring,hz] at he
    exact ⟨v,hv,he.symm⟩
  choose v hv hvP using hChoose
  have hvI:Injective v:=fun i j h=>e.injective (Subtype.ext (by rw[←hvP i,←hvP j,h]))
  obtain ⟨σ,hσI,r,hr,hlt,hper⟩:=normalized_finite_phase_order hm hvI (fun i=>(hv i).1) (fun i=>(hv i).2)
  have hσS:Surjective σ:=Finite.surjective_of_injective hσI
  have hrC(i:Fin m):R.axisPhase (r i)∈C:=by rw[hr,hvP];exact (e (σ i)).2
  refine ⟨m,by rw[←Set.ncard_coe C,ncard_univ],hm,r,hlt,hper,?_⟩
  intro x
  constructor
  · intro hx
    let j:=e.symm ⟨R.axisPhase x,hx⟩
    obtain ⟨i,hi⟩:=hσS j
    have he:R.axisPhase (r i)=R.axisPhase x:=by rw[hr,hvP,hi];simp[j]
    obtain ⟨n,hn⟩:=R.axisPhase_fibers.1 he
    exact ⟨i,n,hn⟩
  · rintro ⟨i,n,rfl⟩;rw[R.axisPhase_period];exact hrC i

/-- Between any two distinct actual lifted marks one full free
interval from the same finite list occurs. Its orientation and
integer turn are retained, not merely the existence of a
subinterval. -/
theorem actual_full_side_between_marks {θ P:ℂ→ℂ}{h:ℝ}
    (R:ReflectedOrdinaryEnd θ P h){C:Set ℂ}{m:ℕ}
    (r:ℕ→ℝ)(hlt:∀i<m,r i<r (i+1))(hper:r m=r 0+1)
    (hCover:∀x:ℝ,R.axisPhase x∈C↔∃i:Fin m,∃n:ℤ,x=r i+n)
    {x y:ℝ}(hx:R.axisPhase x∈C)(hy:R.axisPhase y∈C)(hxy:x<y):
    ∃i:Fin m,∃n:ℤ,x=r i+n∧r i+n<r (i+1)+n∧r (i+1)+n≤y∧
      ∀z∈Ioo (r i+n) (r (i+1)+n),R.axisPhase z∉C:=by
  obtain ⟨i,n,he⟩:=(hCover x).1 hx
  have hfree:∀z∈Ioo (r i+n) (r (i+1)+n),R.axisPhase z∉C:=
    fun z hz=>actual_sorted_interval_mark_free R r hlt hper hCover hz
  have hyN:r (i+1)+n≤y:=by by_contra! h;exact hfree y ⟨he ▸ hxy,h⟩ hy
  exact ⟨i,n,he,by linarith[hlt i i.isLt],hyN,hfree⟩

end GeneralMultibrot.ActualDLInverseFiniteSideMarks
