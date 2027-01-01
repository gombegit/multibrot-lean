/-
The two genuine invariant compact full DL prunings, with actual
outside attachment sectors at both levels. The second selected
residue uses the intended local return period, not the global
number of petals or a degree-two assumption.
-/
module
public import GeneralMultibrot.ActualDLPruningSectorFamily
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualDLPruningSectorFamily GeneralMultibrot.ActualDLMaximalPruning
namespace GeneralMultibrot.ActualDLFatThinTrees
set_option maxHeartbeats 1250000

/-- Actual fat and thin compact full trees with attachment geometry.
The base anchor and second anchor are actual physical retained
phase points. All actual selected strip material is preserved. -/
theorem actual_fat_thin_trees {d n N m i₀ r:ℕ}{hd:2≤d}{c x y:ℂ}{A B P Q:ℝ}{K K' E:Set ℂ}
    (hc:c∈multibrotSet d)(G:Level (n:=n) hd c x A B K)(H:Level (n:=N) hd c y P Q K')
    (hm:0<m)(hmN:m∣N)(hE:IsCompact E)(hEc:IsConnected E)(hEf:IsPreconnected Eᶜ)
    (hEG:E⊆filledJuliaSet d c)(hEM:MapsTo (criticalIter d c) E E)(hAtt:Attached hd c E)
    (hAnchor:(E∩K).Nonempty)
    (hNext:(E∩((criticalIter d c)^[i₀] ''K')).Nonempty)
    (hNest:((criticalIter d c)^[i₀] ''K')⊆((criticalIter d c)^[r] ''K)):
    let T:=Tree G 1 0 E
    let Y:=Tree H m i₀ T
    IsCompact T∧IsConnected T∧IsPreconnected Tᶜ∧MapsTo (criticalIter d c) T T∧
      Attached hd c T∧(∀i:Fin n,T∩G.W i⊆((criticalIter d c)^[i.val] ''K))∧
      (∀j:ℕ,((criticalIter d c)^[j] ''K)∩E⊆T)∧
      IsCompact Y∧IsConnected Y∧IsPreconnected Yᶜ∧MapsTo ((criticalIter d c)^[m]) Y Y∧
      Attached hd c Y∧(∀i:Fin N,i.val%m=i₀%m→Y∩H.W i⊆((criticalIter d c)^[i.val] ''K'))∧
      (∀j:ℕ,((criticalIter d c)^[j] ''K')∩T⊆Y):=by
  let f:=criticalIter d c
  let T:=Tree G 1 0 E
  let Y:=Tree H m i₀ T
  obtain ⟨hTc,hTcon,hTf,hTM,hTstrip,hTmat,hTfree⟩:=actual_DL_selected_strip_tree hc G (m:=1) (i₀:=0)
    one_pos (one_dvd n) hE hEc hEf hEG (by simpa only[iterate_one] using hEM) (by simpa using hAnchor)
  have hTM':MapsTo f T T:=by simpa only[iterate_one] using hTM
  obtain ⟨z,hzE,hzK⟩:=hAnchor
  have hzT:z∈T:=hTmat 0 (by simpa only[iterate_zero,image_id] using (show z∈K∩E from ⟨hzK,hzE⟩))
  have hTatt:=actual_DL_selected_tree_attached hc G hEc.isPreconnected hEG hAtt hzT
  have hTG:T⊆filledJuliaSet d c:=fun w hw=>hEG hw.1
  obtain ⟨w,hwE,hwK⟩:=hNext
  have hwT:w∈T:=hTmat r ⟨hNest hwK,hwE⟩
  obtain ⟨hYc,hYcon,hYf,hYM,hYstrip,hYmat,hYfree⟩:=actual_DL_selected_strip_tree hc H hm hmN hTc hTcon hTf hTG (hTM'.iterate m)
    (show (T∩(f^[i₀] ''K')).Nonempty from ⟨w,hwT,hwK⟩)
  have hwY:w∈Y:=hYmat i₀ ⟨hwK,hwT⟩
  have hYatt:=actual_DL_selected_tree_attached hc H hTcon.isPreconnected hTG hTatt hwY
  exact ⟨hTc,hTcon,hTf,hTM',hTatt,(fun i=>hTstrip i (by rw[Nat.mod_one,Nat.mod_one])),hTmat,hYc,hYcon,hYf,hYM,hYatt,hYstrip,hYmat⟩

end GeneralMultibrot.ActualDLFatThinTrees
