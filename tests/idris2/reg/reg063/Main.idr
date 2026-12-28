import Language.Reflection

%language ElabReflection

UN_UN : Int -> Int
UN_UN x = %runElab check (IVar EmptyFC $ UN $ Basic "x")

UN_DN : Int -> Int
UN_DN x = %runElab check (IVar EmptyFC $ DN "y" $ UN $ Basic "x")

DN_UN : Int -> Int
%runElab declare
  `[ DN_UN ~(IBindVar EmptyFC $ DN "y" $ UN $ Basic "x") = x
   ]

DN_DN : Int -> Int
%runElab declare
  `[ DN_DN ~(IBindVar EmptyFC $ DN "y" $ UN $ Basic "x") = ~(IVar EmptyFC $ DN "z" $ UN $ Basic "x")
   ]
