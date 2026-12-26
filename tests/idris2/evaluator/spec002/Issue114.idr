module Main

data Foo : Type where
  F : Int -> Foo

%spec f, l
liftNum : (f : Int -> Int -> Int) -> (l : Int) -> Int -> Int
liftNum f x y = f x y

%spec f, l
liftNum' : (f : Int -> Int -> Int) -> (l : Foo) -> Foo -> Foo
liftNum' f (F x) (F y) = F (f x y)

plus1 : Int -> Int
plus1 = liftNum (+) 1

plus1' : Foo -> Foo
plus1' = liftNum' (+) (F 1)

plus2' : Foo -> Foo -> Foo
plus2' = liftNum' (+)

Show Foo where
  show (F x) = show x

main : IO ()
main = do printLn (plus1 12)
          printLn (plus2' (F 6) (F 7))
          printLn (plus1' (F 12))
